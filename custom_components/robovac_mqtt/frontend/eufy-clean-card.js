/*
 * eufy-clean-card  —  room + zone cleaning for Eufy (jeppesens/eufy-clean)
 * ----------------------------------------------------------------------------
 * One card, two modes:
 *
 *   ROOMS — pick rooms (tap them on the live map OR in the list), set the settings once for
 *           all picked rooms (mode, passes, suction, water, intensity, edge-mop), optionally
 *           override them for a single room with its tune button, hit Clean. Settings are
 *           held in the card (no helper entities) and embedded in the command. Map taps are
 *           resolved to a room server-side via the integration's `robovac_mqtt.room_at_point`
 *           response service (an entity service — registered under the integration domain,
 *           not `vacuum`).
 *
 *   ZONES — rubber-band up to 10 free-form boxes on the live map and clean those.
 *
 * BUNDLED CARD: this file ships inside the eufy-clean integration and is
 * auto-registered on setup — no www/ copy, no Lovelace "Resources" entry. Drop
 * it on a dashboard:
 *
 *       type: custom:eufy-clean-card
 *       vacuum: vacuum.your_robot
 *       camera: camera.your_robot_map   # optional for rooms; required for ZONES + map taps
 *       # mode: rooms                    # optional initial mode: rooms | zones
 *       # title: My robot                # optional; defaults to the vacuum's name
 *       # selects:                       # optional (ZONES) — global setting selects to surface.
 *       #   - select.your_robot_suction_level   #   Omit to auto-discover the vacuum's suction /
 *       #                                       #   mode / water / intensity selects.
 *
 * Backward compat: the old `type: custom:zone-clean-card` keeps working — it's an
 * alias of this same card that simply opens in ZONES mode (and still requires a camera).
 *
 * How it dispatches (both ride the integration's existing send_command handlers):
 *   ROOMS → vacuum.send_command { command: room_clean,
 *              params: { rooms: [ {id, fan_speed?, water_level?, clean_mode?,
 *                                  clean_intensity?, clean_times?, edge_mopping?}, ... ] } }
 *           (or { room_ids:[...] } when nothing is customized → a plain GENERAL clean).
 *   ZONES → vacuum.send_command { command: zone_clean, params: { zones, clean_times } }
 *
 * Vanilla web component — no Lit, no build, themes itself from HA CSS variables.
 * The map only renders after the robot has cleaned once (or you edit the map in the app).
 */

const MAX_ZONES = 10;
const MIN_FRAC = 0.012; // reject degenerate drags smaller than ~1% of the map in either axis
const TAP_FRAC = 0.03; // a press that moves less than this counts as a tap (rooms mode)
const clamp01 = (v) => Math.min(Math.max(v, 0), 1);
// The card can be loaded twice (the integration's auto-registration plus a manual
// Lovelace resource, or two cache-busting versions); redefining an element throws
// and would abort the whole module, so register each tag only once.
const defineOnce = (tag, cls) => {
  if (!customElements.get(tag)) customElements.define(tag, cls);
};

// --- per-room setting vocabularies: [display label, command value] -------------------------
// Values are the EXACT keys the integration's set_room_custom builder accepts (see
// const.py CLEAN_TYPE_MAP / MOP_LEVEL_MAP / CLEAN_EXTENT_MAP). "" = leave at device default
// (the key is omitted from the payload entirely).
const MODE_OPTS = [
  ["Default", ""],
  ["Vacuum", "vacuum"],
  ["Vac & Mop", "vacuum and mop"],
  ["Mop", "mop"],
];
const MOP_AFTER_VACUUM = "mopping after sweeping";
const WATER_OPTS = [["Default", ""], ["Low", "low"], ["Mid", "middle"], ["High", "high"]];
const INTENSITY_OPTS = [["Default", ""], ["Quick", "quick"], ["Normal", "normal"], ["Narrow", "narrow"]];
const EDGE_OPTS = [["Default", ""], ["On", "on"], ["Off", "off"]]; // on→true, off→false at dispatch
const PASSES_OPTS = [1, 2].map((n) => [`${n}×`, n]);
const DEFAULT_FANS = ["Quiet", "Standard", "Turbo", "Max", "Boost_IQ"];
const ZONE_SELECT_SUFFIXES = ["_suction_level", "_cleaning_mode", "_water_level", "_mop_intensity", "_cleaning_intensity"];

// Escape dynamic text before interpolating it into an innerHTML template. Select options
// are user/cloud-authored — room names (Clean Room), scene names (Scene/Task), and
// fan_speed_list — decoded from MQTT, so unescaped they're a stored DOM-XSS vector.
const esc = (s) =>
  String(s).replace(
    /[&<>"']/g,
    (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c])
  );

const segHtml = (act, k, pairs, value, cls = "") =>
  `<div class="seg ${cls}" role="group">${pairs
    .map(
      ([label, v, html]) =>
        `<button type="button" aria-pressed="${String(v) === String(value)}" data-act="${act}" data-k="${esc(k)}" data-v="${esc(v)}"${
          html ? ` title="${esc(label)}" aria-label="${esc(label)}"` : ""
        }>${html || esc(label)}</button>`
    )
    .join("")}</div>`;

const optLabel = (pairs, value) => (pairs.find((p) => p[1] === value) || [value])[0];

class EufyCleanCard extends HTMLElement {
  constructor() {
    super();
    this.attachShadow({ mode: "open" });
    // zones state
    this._zones = []; // committed zones: {x0,y0,x1,y1} normalized
    this._drag = null; // in-progress drag
    this._cleanTimes = 1; // passes per zone (Zone.clean_times)
    // rooms state
    this._sel = []; // selected room ids, in tap order = clean order
    this._jobCfg = this._defaultRoomCfg();
    this._roomCfg = {}; // id -> sparse per-room overrides of _jobCfg
    this._scope = null;
    this._openOpt = null;
    this._roomPins = {}; // id -> {nx, ny} tap point for the on-map pin (map-selected rooms)
    this._lastRooms = []; // last rendered room list
    this._roomIdKey = null; // signature of the rendered room-ID set (selection-prune trigger)
    this._tapStart = null; // press origin while detecting a rooms-mode tap
    this._segments = null; // vacuum/get_segments result: rooms of every known map ("<map>:<room>")
    this._segSig = null; // signature that triggers a segments refetch
    this._floor = null; // map id whose rooms are listed (null = active map)
    // shared
    this._built = false;
    this._dispatching = false; // in-flight send guard (prevents double-dispatch)
    this._lastImgSrc = "";
    // map switch
    this._mapSwitchEntity = null; // resolved Switch Map select entity id (or null)
    this._mapSwitchSig = null; // Switch Map option-list signature (rebuild guard)
    this._mapSwitchPending = null; // target label of an in-flight switch (debounce)
    this._mapSwitchPendingAt = 0; // Date.now() of that switch (timeout fallback)
    this._lastActiveMap = null; // last-seen Active Map sensor value (switch detector)
  }

  // ROOMS for eufy-clean-card; the zone-clean-card alias overrides this to ZONES.
  get _defaultMode() {
    return "rooms";
  }

  setConfig(config) {
    if (!config || !config.vacuum) throw new Error("eufy-clean-card: 'vacuum' is required");
    const m = config.mode;
    // Zones needs a live map to draw on. If this card defaults to (or is configured
    // for) zones, a camera is required — fail loudly rather than silently demote to
    // rooms (preserves the old zone-clean-card behaviour for the alias).
    if ((m === "zones" || this._defaultMode === "zones") && !config.camera) {
      throw new Error("eufy-clean-card: 'camera' is required for zones mode");
    }
    this._config = {
      selects: [],
      ...config,
    };
    this._mode = m === "zones" || m === "rooms" ? m : this._defaultMode;
    // transient selections reset on (re)configure; setting choices are kept
    this._zones = [];
    this._drag = null;
    this._sel = [];
    this._scope = null;
    this._roomPins = {};
    this._lastActiveMap = null;
    this._mapSwitchPending = null;
    if (this._built) {
      this._roomIdKey = null; // re-prune the selection on next sync
      this._applyMode();
      this._syncDynamic(); // refresh now, don't wait for the next hass tick
    }
  }

  set hass(hass) {
    this._hass = hass;
    if (!this._built) this._build();
    this._syncDynamic();
  }

  getCardSize() {
    return 8;
  }

  connectedCallback() {
    this._startPolling();
  }

  disconnectedCallback() {
    clearTimeout(this._pollTimer);
    this._pollTimer = null;
    clearTimeout(this._statusTimer);
    this._statusTimer = null;
  }

  _hasCamera() {
    return !!(this._config && this._config.camera);
  }

  // Keep the map fresh while the robot moves; just re-check while it's parked. Stops when the
  // card leaves the DOM. (No-op when no camera is configured.)
  _startPolling() {
    clearTimeout(this._pollTimer);
    const tick = () => {
      const active = this._hasCamera() && this._vacuumActive();
      if (active) this._refreshMap();
      this._pollTimer = setTimeout(tick, active ? 3000 : 10000);
    };
    this._pollTimer = setTimeout(tick, 3000);
  }

  _vacuumActive() {
    const v = this._hass && this._hass.states[this._config.vacuum];
    const s = v && v.state;
    return s === "cleaning" || s === "returning";
  }

  // Re-fetch the camera image with a fresh cache-bust. Skipped mid-draw so the backdrop never
  // swaps out from under an in-progress zone box.
  _refreshMap() {
    if (!this._built || !this._hass || this._drag || !this._hasCamera()) return;
    const cam = this._hass.states[this._config.camera];
    const pic = cam && cam.attributes && cam.attributes.entity_picture;
    if (!pic) return;
    const src = pic + (pic.includes("?") ? "&" : "?") + "_=" + Date.now();
    this._els.img.src = src;
    this._lastImgSrc = src;
  }

  _put(el, html) {
    if (el._html === html) return;
    const key = (b) => `${b.dataset.act}|${b.dataset.k}|${b.dataset.v}`;
    const active = this.shadowRoot.activeElement;
    const focused = active && active.dataset.act && el.contains(active) ? key(active) : null;
    el.innerHTML = html;
    el._html = html;
    if (focused) {
      const next = [...el.querySelectorAll("[data-act]")].find((b) => key(b) === focused);
      if (next) next.focus();
    }
  }

  // --- one-time DOM skeleton + listeners -----------------------------------------------------
  _build() {
    this.shadowRoot.innerHTML = `
      <style>
        :host { --ecc-fill: color-mix(in srgb, var(--disabled-color, #bdbdbd) 20%, transparent);
                --ecc-tint: color-mix(in srgb, var(--primary-color) 20%, transparent);
                --ecc-r: var(--ha-border-radius-lg, 12px); }
        ha-card { padding: 16px; }
        [hidden] { display: none !important; }
        .root { container-type: inline-size; display: flex; flex-direction: column; gap: 12px;
                font-size: var(--ha-font-size-m, 14px); line-height: 1.3; --mdc-icon-size: 20px; }
        button { font: inherit; color: inherit; border: 0; background: none; padding: 0; margin: 0; cursor: pointer;
                 -webkit-tap-highlight-color: transparent;
                 transition: background-color 180ms ease-in-out, box-shadow 180ms ease-in-out, opacity 180ms ease-in-out; }
        button:disabled { cursor: default; }
        button:focus-visible, select:focus-visible { outline: none; box-shadow: 0 0 0 2px var(--primary-color); }
        ha-icon { display: flex; flex: none; }

        .head { display: flex; flex-wrap: wrap; align-items: center; gap: 12px; }
        .ident { flex: 1; min-width: 0; display: flex; align-items: center; gap: 12px; text-align: left;
                 border-radius: var(--ecc-r); }
        .tile-icon { width: 36px; height: 36px; border-radius: 50%; display: grid; place-items: center; flex: none;
                     background: var(--ecc-fill); color: var(--state-inactive-color, var(--secondary-text-color));
                     --mdc-icon-size: 24px; }
        .tile-icon.on { background: var(--ecc-tint); color: var(--primary-color); }
        .tile-icon.err { background: color-mix(in srgb, var(--error-color) 20%, transparent); color: var(--error-color); }
        .info { display: flex; flex-direction: column; min-width: 0; }
        .info span { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
        .primary { font-weight: 500; }
        .secondary { font-size: var(--ha-font-size-s, 12px); color: var(--secondary-text-color); }

        .seg { display: flex; height: 42px; border-radius: var(--ecc-r); background: var(--ecc-fill); }
        .seg button { flex: 1; min-width: 0; padding: 0 4px; border-radius: var(--ecc-r); font-weight: 500;
                      display: flex; align-items: center; justify-content: center; gap: 6px;
                      white-space: nowrap; overflow: hidden; }
        .seg button[aria-pressed="true"] { background: var(--primary-color); color: var(--text-primary-color, #fff); }
        .seg.dense button { font-size: 12px; }
        .seg.dim { opacity: 0.4; pointer-events: none; }
        .modes { order: 2; }
        .modes .seg { width: 84px; height: 36px; }
        .floors { order: 3; flex: 1 0 100%; }
        .floors .seg { height: 40px; }
        .here { width: 6px; height: 6px; border-radius: 50%; flex: none; background: var(--primary-color); }
        .seg button[aria-pressed="true"] .here { background: currentColor; }

        /* Switch Map picker (surfaces the fork's select.<slug>_switch_map) when the
           integration reports no per-map rooms to build the floor buttons from */
        .mapbar { display: flex; align-items: center; gap: 8px; }
        .lbl { font-size: var(--ha-font-size-s, 12px); color: var(--secondary-text-color); }
        select { font: inherit; height: 42px; padding: 0 12px; border: 0; border-radius: var(--ecc-r); min-width: 0;
                 background: var(--ecc-fill); color: var(--primary-text-color); }
        .mapbar select { flex: 0 1 240px; }

        .body { display: flex; flex-direction: column; gap: 12px; }
        .side { display: flex; flex-direction: column; gap: 8px; min-width: 0; }
        .map-wrap { position: relative; border-radius: var(--ecc-r); overflow: hidden; background: #e4e6ea; }
        .map-wrap.empty { aspect-ratio: var(--ecc-ratio, 4 / 3); background: var(--ecc-fill); }
        .map-wrap img { display: block; width: 100%; height: auto; user-select: none; -webkit-user-drag: none; }
        /* width/height:100% are REQUIRED — an inline <svg> is a replaced element with a default
           300x150 intrinsic size; inset:0 alone does NOT stretch it. */
        .overlay { position: absolute; inset: 0; width: 100%; height: 100%; }
        .overlay.draw { touch-action: none; }
        .mapmsg { position: absolute; inset: 0; display: flex; flex-direction: column; align-items: center;
                  justify-content: center; gap: 8px; padding: 16px; text-align: center;
                  color: var(--secondary-text-color); --mdc-icon-size: 28px; }
        .mapmsg small { font-size: var(--ha-font-size-s, 12px); }
        .pill { height: 36px; padding: 0 16px; border-radius: var(--ha-border-radius-pill, 9999px);
                background: var(--ecc-tint); color: var(--primary-color); font-weight: 500; white-space: nowrap; }
        .pill:disabled { opacity: 0.6; }

        .rooms, .job, .settings, .field { display: flex; flex-direction: column; gap: 8px; }
        .field { gap: 4px; }
        .sec-h { display: flex; align-items: center; justify-content: space-between; gap: 8px; min-height: 24px;
                 margin-top: 4px; font-weight: 500; color: var(--secondary-text-color); }
        .links { display: flex; gap: 16px; }
        .txt { padding: 2px 0; border-radius: 4px; color: var(--primary-color); font-weight: 500; white-space: nowrap; }
        .empty { padding: 12px 0; color: var(--secondary-text-color); }
        .chips { display: grid; grid-template-columns: repeat(auto-fill, minmax(152px, 1fr)); gap: 8px; }
        .room { display: flex; align-items: center; height: 44px; min-width: 0; border-radius: var(--ecc-r);
                background: var(--ecc-fill); transition: background-color 180ms ease-in-out; }
        .room.on { background: var(--ecc-tint); }
        .pick { flex: 1; min-width: 0; height: 100%; display: flex; align-items: center; gap: 8px; padding: 0 12px;
                border-radius: var(--ecc-r); font-weight: 500; text-align: left; }
        .room.on .pick { padding-right: 0; }
        .order { width: 22px; height: 22px; border-radius: 50%; display: grid; place-items: center; flex: none;
                 background: var(--primary-color); color: var(--text-primary-color, #fff); font-size: 12px; font-weight: 700; }
        .rname { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
        .tune { position: relative; width: 32px; height: 32px; margin-right: 4px; border-radius: 50%; display: grid;
                place-items: center; flex: none; color: var(--secondary-text-color); --mdc-icon-size: 18px; }
        .tune.on { background: var(--ecc-tint); color: var(--primary-color); }
        .tune.has::after { content: ""; position: absolute; top: 3px; right: 3px; width: 7px; height: 7px;
                           border-radius: 50%; background: var(--primary-color); }

        .row2 { display: grid; grid-template-columns: 80px minmax(0, 1fr) minmax(0, 1fr) 40px; gap: 8px; }
        .vchip { display: flex; align-items: center; justify-content: space-between; gap: 2px; height: 42px; min-width: 0;
                 padding: 0 4px 0 10px; border-radius: var(--ecc-r); background: var(--ecc-fill); font-weight: 500;
                 text-align: left; --mdc-icon-size: 16px; }
        .vchip.more { justify-content: center; padding: 0; --mdc-icon-size: 20px; }
        .vchip.set, .vchip.more.open { background: var(--ecc-tint); }
        .vchip:disabled, .toggle:disabled { opacity: 0.4; }
        .vchip.open ha-icon { transform: rotate(180deg); }
        .vt { display: flex; flex-direction: column; min-width: 0; }
        .vt > * { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
        .vt small { font-size: inherit; }
        .vchip.set small { font-size: 11px; font-weight: 400; color: var(--secondary-text-color); }
        .toggle { height: 42px; padding: 0 12px; border-radius: var(--ecc-r); background: var(--ecc-fill);
                  font-weight: 500; text-align: left; }
        .toggle[aria-pressed="true"] { background: var(--primary-color); color: var(--text-primary-color, #fff); }

        .status { min-height: 16px; margin-top: 4px; font-size: var(--ha-font-size-s, 12px);
                  color: var(--secondary-text-color); }
        .clean { height: 48px; border-radius: var(--ha-border-radius-pill, 9999px); display: flex; align-items: center;
                 justify-content: center; gap: 8px; background: var(--primary-color);
                 color: var(--text-primary-color, #fff); font-size: var(--ha-font-size-l, 16px); font-weight: 500;
                 --mdc-icon-size: 22px; }
        .clean:disabled { background: var(--ecc-fill); color: var(--disabled-text-color, var(--secondary-text-color)); }

        @media (hover: hover) {
          .seg button:not([aria-pressed="true"]):hover, .room:not(.on) .pick:hover, .tune:hover,
          .vchip:not(:disabled):hover, .toggle:not(:disabled):not([aria-pressed="true"]):hover { background: var(--ecc-tint); }
          .txt:hover { text-decoration: underline; }
          .clean:not(:disabled):hover, .pill:not(:disabled):hover { filter: brightness(1.08); }
        }

        @container (min-width: 720px) {
          .floors { order: 2; flex: 0 1 340px; }
          .modes { order: 3; }
          .body:not(.nomap) { display: grid; grid-template-columns: minmax(0, 1.15fr) minmax(0, 1fr); gap: 16px;
                              align-items: start; }
          .body:not(.nomap) .rooms .sec-h { margin-top: 0; }
        }

        rect.zone { fill: var(--primary-color); fill-opacity: 0.22; stroke: var(--primary-color); stroke-width: 2; }
        rect.draft { fill: var(--primary-color); fill-opacity: 0.12; stroke: var(--primary-color); stroke-width: 2; stroke-dasharray: 6 4; }
        text.num { fill: var(--text-primary-color, #fff); font-size: 13px; font-weight: 700;
                   paint-order: stroke; stroke: var(--primary-color); stroke-width: 3; }
        circle.pin { fill: var(--primary-color); stroke: #fff; stroke-width: 2; }
        text.pinnum { fill: var(--text-primary-color, #fff); font-size: 12px; font-weight: 700; text-anchor: middle; }
      </style>
      <ha-card>
        <div class="root">
          <div class="head">
            <button class="ident" type="button" data-act="info"></button>
            <div class="floors" hidden></div>
            <div class="modes" hidden></div>
          </div>
          <div class="mapbar" hidden>
            <span class="lbl">Map</span>
            <select class="mapswitch" aria-label="Map"></select>
          </div>
          <div class="body">
            <div class="map-wrap">
              <img class="map" alt="vacuum map" />
              <svg class="overlay" preserveAspectRatio="none"></svg>
              <div class="mapmsg" hidden></div>
            </div>
            <div class="side">
              <div class="rooms"></div>
              <div class="job"></div>
              <div class="settings" hidden></div>
              <div class="status"></div>
              <button class="clean" type="button" data-act="clean" disabled></button>
            </div>
          </div>
        </div>
      </ha-card>
    `;

    const q = (s) => this.shadowRoot.querySelector(s);
    this._els = {
      root: q(".root"),
      ident: q(".ident"),
      floors: q(".floors"),
      modes: q(".modes"),
      mapbar: q(".mapbar"),
      mapswitch: q(".mapswitch"),
      body: q(".body"),
      mapWrap: q(".map-wrap"),
      img: q("img.map"),
      overlay: q("svg.overlay"),
      mapmsg: q(".mapmsg"),
      rooms: q(".rooms"),
      job: q(".job"),
      settings: q(".settings"),
      status: q(".status"),
      clean: q("button.clean"),
    };

    this._els.root.addEventListener("click", (e) => {
      const t = e.target.closest("[data-act]");
      if (t && !t.disabled) this._act(t.dataset.act, t.dataset.v, t.dataset.k);
    });
    this._els.settings.addEventListener("change", (e) => {
      const eid = e.target.dataset.entity;
      if (eid && this._hass) {
        this._hass.callService("select", "select_option", { entity_id: eid, option: e.target.value });
      }
    });
    this._els.mapswitch.addEventListener("change", () => this._switchMap(this._els.mapswitch.value));
    this._els.img.addEventListener("load", () => {
      const img = this._els.img;
      if (img.naturalHeight) {
        this._els.mapWrap.style.setProperty("--ecc-ratio", `${img.naturalWidth} / ${img.naturalHeight}`);
      }
    });

    // overlay pointer handlers (mouse + touch): draw boxes in zones, tap-to-pick in rooms
    const ov = this._els.overlay;
    const toFrac = (e) => {
      const r = ov.getBoundingClientRect();
      return { x: clamp01((e.clientX - r.left) / r.width), y: clamp01((e.clientY - r.top) / r.height) };
    };
    ov.addEventListener("pointerdown", (e) => {
      if (this._els.img.hidden) return; // no map shown
      if (this._mode === "zones") {
        ov.setPointerCapture(e.pointerId);
        const p = toFrac(e);
        this._drag = { x0: p.x, y0: p.y, x1: p.x, y1: p.y };
        this._renderOverlay();
      } else {
        this._tapStart = toFrac(e); // rooms: remember where the press began (tap vs scroll)
      }
    });
    ov.addEventListener("pointermove", (e) => {
      if (!this._drag) return; // only a zone drag tracks movement
      const p = toFrac(e);
      this._drag.x1 = p.x;
      this._drag.y1 = p.y;
      this._renderOverlay();
    });
    const finishZone = () => {
      if (!this._drag) return;
      const d = this._drag;
      this._drag = null;
      const x0 = Math.min(d.x0, d.x1), x1 = Math.max(d.x0, d.x1);
      const y0 = Math.min(d.y0, d.y1), y1 = Math.max(d.y0, d.y1);
      if (x1 - x0 >= MIN_FRAC && y1 - y0 >= MIN_FRAC && this._zones.length < MAX_ZONES) {
        this._zones.push({ x0, y0, x1, y1 });
      }
      this._renderOverlay();
      this._renderLocal();
    };
    ov.addEventListener("pointerup", (e) => {
      if (this._mode === "zones") {
        finishZone();
        return;
      }
      const start = this._tapStart;
      this._tapStart = null;
      if (!start) return;
      const p = toFrac(e);
      if (Math.hypot(p.x - start.x, p.y - start.y) < TAP_FRAC) this._resolveRoomTap(p.x, p.y);
    });
    ov.addEventListener("pointercancel", () => {
      this._drag = null;
      this._tapStart = null;
      this._renderOverlay();
    });

    this._built = true;
    this._applyMode();
  }

  _act(act, v, k) {
    switch (act) {
      case "info":
        this.dispatchEvent(
          new CustomEvent("hass-more-info", { detail: { entityId: this._config.vacuum }, bubbles: true, composed: true })
        );
        return;
      case "clean":
        this._clean();
        return;
      case "mode":
        this._setMode(v);
        return;
      case "floor":
        this._selectFloor(v);
        return;
      case "room":
        this._toggleRoom(v);
        return;
      case "clear":
        this._clearAll();
        return;
      case "ent":
        this._hass.callService("select", "select_option", { entity_id: k, option: v });
        return;
      case "loadmap":
        this._switchMap(this._floorOption(this._shownFloor()));
        break;
      case "all":
        this._sel = this._sel.concat(this._lastRooms.map((r) => r.id).filter((id) => !this._sel.includes(id)));
        break;
      case "tune":
        this._scope = this._scope === v ? null : v;
        break;
      case "scopeall":
        this._scope = null;
        break;
      case "zonedel":
        this._zones.splice(Number(v), 1);
        break;
      case "zpasses":
        this._cleanTimes = Number(v);
        break;
      case "set":
        this._setCfg(k, k === "clean_times" ? Number(v) : v);
        break;
      case "seq":
        this._setCfg("seq", !this._curCfg().seq);
        break;
      case "open":
        this._openOpt = this._openOpt === v ? null : v;
        break;
      case "reset":
        this._jobCfg = this._defaultRoomCfg();
        this._roomCfg = {};
        break;
    }
    this._renderOverlay();
    this._syncDynamic();
  }

  // --- mode -----------------------------------------------------------------------------------
  _setMode(mode) {
    if (mode !== "rooms" && mode !== "zones") return;
    this._mode = mode;
    // drop any sticky status from the mode we're leaving so the prompt repaints
    this._statusSticky = false;
    clearTimeout(this._statusTimer);
    this._applyMode();
    this._syncDynamic();
  }

  // Show/hide the map for the active configuration. With no camera, the card is rooms-only (no
  // map, no toggle). The map overlay is interactive in BOTH modes when a map exists.
  _applyMode() {
    if (!this._built) return;
    const hasCam = this._hasCamera();
    if (this._mode === "zones" && !hasCam) this._mode = "rooms"; // can't draw zones without a map
    this._els.mapWrap.hidden = !hasCam;
    this._els.body.classList.toggle("nomap", !hasCam);
    const zones = this._mode === "zones";
    this._els.overlay.classList.toggle("draw", zones);
    this._els.overlay.style.cursor = zones ? "crosshair" : "pointer";
    this._renderOverlay(); // repaint the correct overlay content for the mode
  }

  // --- zones: settings selects ---------------------------------------------------------------
  // Effective select list: explicit `selects:` if given, else the vacuum's suction / mode /
  // water / intensity selects (`select.<vacuum-slug>_*`) so the card is plug-in with just
  // vacuum + camera.
  _effectiveSelects() {
    if (this._config.selects && this._config.selects.length) return this._config.selects;
    if (!this._hass) return [];
    const slug = this._config.vacuum.split(".")[1] || "";
    if (!slug) return [];
    return ZONE_SELECT_SUFFIXES.map((s) => `select.${slug}${s}`).filter((e) => this._hass.states[e]);
  }

  _syncZoneSelects() {
    const hass = this._hass;
    const vac = hass.states[this._config.vacuum];
    const prefix = `${(vac && vac.attributes.friendly_name) || ""} `;
    const fields = this._effectiveSelects().map((eid) => {
      const st = hass.states[eid];
      if (!st) return "";
      const name = (st.attributes && st.attributes.friendly_name) || eid;
      const opts = (st.attributes && st.attributes.options) || [];
      const control =
        opts.length <= 5 && opts.every((o) => String(o).length <= 9)
          ? segHtml("ent", eid, opts.map((o) => [String(o).replace(/_/g, " "), o]), st.state)
          : `<select data-entity="${esc(eid)}">${opts
              .map((o) => `<option value="${esc(o)}"${o === st.state ? " selected" : ""}>${esc(o)}</option>`)
              .join("")}</select>`;
      return `<div class="field"><div class="lbl">${esc(
        name.startsWith(prefix) ? name.slice(prefix.length) : name
      )}</div>${control}</div>`;
    });
    this._put(this._els.settings, fields.join(""));
  }

  // --- rooms ----------------------------------------------------------------------------------
  // Pull the cleanable rooms from the vacuum entity's attributes (id + name). Both `rooms` and
  // `segments` carry the same shape; prefer `rooms`. All Eufy room ids are numeric.
  _rooms() {
    const floors = this._floors();
    if (floors.length) {
      const floor = this._shownFloor();
      return (this._segments || [])
        .filter((s) => String(s.id).split(":")[0] === floor)
        .map((s) => ({ id: String(s.id), name: s.name || `Room ${s.id}` }));
    }
    const v = this._hass && this._hass.states[this._config.vacuum];
    const a = (v && v.attributes) || {};
    const raw = Array.isArray(a.rooms) && a.rooms.length ? a.rooms : Array.isArray(a.segments) ? a.segments : [];
    const out = [];
    for (const r of raw) {
      if (!r || r.id == null) continue;
      if (!Number.isFinite(Number(r.id))) continue;
      out.push({ id: String(Number(r.id)), name: r.name || `Room ${r.id}` });
    }
    return out;
  }

  // Maps known to the integration, from map-qualified segment ids: [{map, name}] in id order.
  _floors() {
    const seen = new Map();
    for (const s of this._segments || []) {
      const [map, room] = String(s.id).split(":");
      if (room === undefined) continue;
      if (!seen.has(map)) seen.set(map, s.group || `Map ${map}`);
    }
    return [...seen].map(([map, name]) => ({ map, name })).sort((a, b) => Number(a.map) - Number(b.map));
  }

  _activeMap() {
    const id = this._resolveSiblingEntity("sensor", "_active_map");
    const st = id && this._hass.states[id];
    return st && !["unknown", "unavailable", ""].includes(st.state) ? String(st.state) : null;
  }

  _shownFloor() {
    const floors = this._floors().map((f) => f.map);
    if (this._floor && floors.includes(this._floor)) return this._floor;
    const active = this._activeMap();
    return active && floors.includes(active) ? active : floors[0] || null;
  }

  // Refetch all maps' rooms when the active map or its room list changes.
  _syncSegments() {
    const v = this._hass.states[this._config.vacuum];
    const a = (v && v.attributes) || {};
    const sig = `${this._activeMap()}|${JSON.stringify(a.rooms || a.segments || [])}`;
    if (sig === this._segSig) return;
    this._segSig = sig;
    this._hass
      .callWS({ type: "vacuum/get_segments", entity_id: this._config.vacuum })
      .then((r) => {
        this._segments = (r && r.segments) || [];
        this._syncDynamic();
      })
      .catch(() => {
        this._segments = [];
      });
  }

  _selectFloor(map) {
    if (map === this._shownFloor()) return;
    this._floor = map;
    this._sel = [];
    this._zones = [];
    this._scope = null;
    this._roomPins = {};
    this._roomIdKey = null;
    this._renderOverlay();
    this._syncDynamic();
  }

  _floorOption(map) {
    const st = this._mapSwitchEntity && this._hass.states[this._mapSwitchEntity];
    const opts = (st && st.attributes && st.attributes.options) || [];
    return opts.find((o) => String(o).endsWith(`(ID: ${map})`));
  }

  // Fire the fork's select.<slug>_switch_map (=> map_load). Debounced: disable until the
  // active map reflects the pick, so a rapid second switch can't fire mid-transition (that
  // produces the fork's merged-map ghost).
  _switchMap(option) {
    if (!this._hass || !this._mapSwitchEntity || !option) return;
    this._mapSwitchPending = option;
    this._mapSwitchPendingAt = Date.now();
    this._els.mapswitch.disabled = true;
    this._hass.callService("select", "select_option", { entity_id: this._mapSwitchEntity, option });
  }

  _syncNav() {
    const hass = this._hass;
    const vac = hass.states[this._config.vacuum];
    const floors = this._floors();
    const active = this._activeMap();
    const activeFloor = floors.find((f) => f.map === active);
    const fmt = (st) => (hass.formatEntityState ? hass.formatEntityState(st) : st.state);
    const facts = [];
    if (vac) facts.push(fmt(vac));
    const batteryId = this._resolveSiblingEntity("sensor", "_battery");
    const battery = batteryId && hass.states[batteryId];
    if (battery && Number.isFinite(Number(battery.state))) facts.push(fmt(battery));
    if (floors.length > 1 && activeFloor) facts.push(activeFloor.name);
    const tone = vac && vac.state === "error" ? " err" : this._vacuumActive() ? " on" : "";
    const name = this._config.title || (vac && vac.attributes.friendly_name) || "Eufy Clean";
    this._put(
      this._els.ident,
      `<span class="tile-icon${tone}"><ha-icon icon="mdi:robot-vacuum"></ha-icon></span>` +
        `<span class="info"><span class="primary">${esc(name)}</span>` +
        `<span class="secondary">${esc(facts.join(" · "))}</span></span>`
    );

    const floorPairs = floors.map((f) => [f.name, f.map, f.map === active ? `${esc(f.name)}<i class="here"></i>` : ""]);
    this._put(this._els.floors, floors.length > 1 ? segHtml("floor", "", floorPairs, this._shownFloor()) : "");
    this._els.floors.hidden = floors.length < 2;

    const hasCam = this._hasCamera();
    const modePairs = [
      ["Rooms", "rooms", '<ha-icon icon="mdi:floor-plan"></ha-icon>'],
      ["Zones", "zones", '<ha-icon icon="mdi:selection-drag"></ha-icon>'],
    ];
    this._put(this._els.modes, hasCam ? segHtml("mode", "", modePairs, this._mode) : "");
    this._els.modes.hidden = !hasCam;

    this._offFloor = floors.length > 1 && !!active && this._shownFloor() !== active;
    this._activeFloorName = activeFloor ? activeFloor.name : active;
  }

  _syncMap() {
    if (!this._hasCamera()) return;
    const cam = this._hass.states[this._config.camera];
    const pic = cam && cam.attributes && cam.attributes.entity_picture;
    let msg = "";
    if (this._offFloor) {
      const pending = this._mapSwitchPending != null;
      msg =
        `<ha-icon icon="mdi:robot-vacuum"></ha-icon><div>Robot is on ${esc(this._activeFloorName)}</div>` +
        (this._floorOption(this._shownFloor())
          ? `<button class="pill" type="button" data-act="loadmap"${pending ? " disabled" : ""}>${
              pending ? "Switching…" : "Load this map"
            }</button>`
          : "") +
        (this._mode === "rooms" ? "<small>Clean switches the map automatically.</small>" : "");
    } else if (!pic) {
      msg = "<div>Waiting for the map… run a clean once (or edit the map in the app) so it renders.</div>";
    }
    this._els.img.hidden = !!msg;
    this._els.overlay.toggleAttribute("hidden", !!msg);
    this._els.mapmsg.hidden = !msg;
    this._els.mapWrap.classList.toggle("empty", !!msg);
    this._put(this._els.mapmsg, msg);
    if (!pic) {
      this._els.img.removeAttribute("src");
      this._lastImgSrc = "";
      return;
    }
    // backdrop — an INSTANT refresh whenever the camera entity changes (last_updated) or on
    // first paint. Between those, _startPolling keeps it fresh.
    const lu = cam.last_updated || "";
    if (lu !== this._lastCamUpdate || !this._lastImgSrc) {
      this._lastCamUpdate = lu;
      this._refreshMap();
    }
  }

  _fanOptions() {
    const v = this._hass && this._hass.states[this._config.vacuum];
    const list = (v && v.attributes && v.attributes.fan_speed_list) || DEFAULT_FANS;
    const pretty = (s) => String(s).replace(/_/g, " ");
    return [["Default", ""]].concat(list.map((s) => [pretty(s), s]));
  }

  _defaultRoomCfg() {
    return { clean_mode: "", fan_speed: "", water_level: "", clean_intensity: "", clean_times: 1, edge: "", seq: false };
  }

  _cfg(id) {
    return { ...this._jobCfg, ...this._roomCfg[id] };
  }

  _curCfg() {
    return this._scope ? this._cfg(this._scope) : this._jobCfg;
  }

  _setCfg(key, value) {
    if (!this._scope) {
      this._jobCfg[key] = value;
      return;
    }
    const over = { ...this._roomCfg[this._scope], [key]: value };
    if (value === this._jobCfg[key]) delete over[key];
    if (Object.keys(over).length) this._roomCfg[this._scope] = over;
    else delete this._roomCfg[this._scope];
  }

  _effective(c) {
    const mops = c.clean_mode !== "vacuum";
    return {
      clean_mode: c.clean_mode === "vacuum and mop" && c.seq ? MOP_AFTER_VACUUM : c.clean_mode,
      fan_speed: c.clean_mode === "mop" ? "" : c.fan_speed,
      water_level: mops ? c.water_level : "",
      clean_intensity: c.clean_intensity,
      clean_times: c.clean_times,
      edge: mops ? c.edge : "",
    };
  }

  _renderRooms() {
    const head = (title, links) => `<div class="sec-h"><span>${title}</span><span class="links">${links}</span></div>`;
    const link = (act, label) => `<button class="txt" type="button" data-act="${act}">${label}</button>`;
    if (this._mode === "zones") {
      const chips = this._zones.map(
        (_, i) =>
          `<div class="room on"><span class="pick"><span class="order">${i + 1}</span>` +
          `<span class="rname">Zone ${i + 1}</span></span>` +
          `<button class="tune" type="button" data-act="zonedel" data-v="${i}" title="Remove zone ${i + 1}"` +
          ` aria-label="Remove zone ${i + 1}"><ha-icon icon="mdi:close"></ha-icon></button></div>`
      );
      this._put(
        this._els.rooms,
        head("Zones", chips.length ? link("clear", "Clear") : "") +
          (chips.length
            ? `<div class="chips">${chips.join("")}</div>`
            : `<div class="empty">Drag on the map to draw up to ${MAX_ZONES} zones.</div>`)
      );
      return;
    }
    const rooms = this._lastRooms;
    const n = this._sel.length;
    const chips = rooms.map((room) => {
      const i = this._sel.indexOf(room.id);
      const id = esc(room.id);
      const name = esc(room.name);
      const scoped = this._scope === room.id;
      return (
        `<div class="room${i >= 0 ? " on" : ""}">` +
        `<button class="pick" type="button" data-act="room" data-v="${id}" aria-pressed="${i >= 0}">` +
        `${i >= 0 ? `<span class="order">${i + 1}</span>` : ""}<span class="rname">${name}</span></button>` +
        (i >= 0
          ? `<button class="tune${scoped ? " on" : ""}${this._roomCfg[room.id] ? " has" : ""}" type="button"` +
            ` data-act="tune" data-v="${id}" aria-pressed="${scoped}" title="Settings for ${name} only"` +
            ` aria-label="Settings for ${name} only"><ha-icon icon="mdi:tune-variant"></ha-icon></button>`
          : "") +
        `</div>`
      );
    });
    this._put(
      this._els.rooms,
      head("Rooms", (n < rooms.length ? link("all", "All") : "") + (n ? link("clear", "Clear") : "")) +
        (chips.length
          ? `<div class="chips">${chips.join("")}</div>`
          : '<div class="empty">No rooms found yet — run a clean once (or open the Eufy app) so the map and rooms load.</div>')
    );
  }

  _renderJob() {
    if (this._mode === "zones") {
      this._put(
        this._els.job,
        `<div class="sec-h"><span>Settings</span></div><div class="field"><div class="lbl">Passes</div>` +
          `<div class="row2">${segHtml("zpasses", "", PASSES_OPTS, this._cleanTimes)}</div></div>`
      );
      return;
    }
    const c = this._curCfg();
    const mops = c.clean_mode !== "vacuum";
    const vacuums = c.clean_mode !== "mop";
    const sequential = c.clean_mode === "vacuum and mop";
    if ((this._openOpt === "fan" && !vacuums) || (this._openOpt === "water" && !mops)) this._openOpt = null;
    const open = this._openOpt;
    const fans = this._fanOptions();
    const n = this._sel.length;
    const scoped = this._lastRooms.find((r) => r.id === this._scope);
    const dirty =
      Object.keys(this._roomCfg).length || JSON.stringify(this._jobCfg) !== JSON.stringify(this._defaultRoomCfg());
    const link = scoped
      ? '<button class="txt" type="button" data-act="scopeall">All rooms</button>'
      : dirty
        ? '<button class="txt" type="button" data-act="reset">Reset</button>'
        : "";
    const title = scoped ? `${esc(scoped.name)} only` : n ? `${n} room${n > 1 ? "s" : ""}` : "";
    const chip = (key, label, pairs, value, enabled) =>
      `<button class="vchip${value ? " set" : ""}${open === key ? " open" : ""}" type="button" data-act="open"` +
      ` data-v="${key}" aria-expanded="${open === key}"${enabled ? "" : " disabled"}><span class="vt">` +
      `<small>${label}</small>${value ? `<span>${esc(optLabel(pairs, value))}</span>` : ""}</span>` +
      `<ha-icon icon="mdi:chevron-down"></ha-icon></button>`;
    const row = (label, key, pairs, cls) => `<div class="lbl">${label}</div>${segHtml("set", key, pairs, c[key], cls)}`;
    const moreSet = c.clean_intensity || (mops && c.edge) || (sequential && c.seq);
    let expand = "";
    if (open === "fan") expand = row("Suction", "fan_speed", fans, fans.length > 5 ? "dense" : "");
    if (open === "water") expand = row("Water", "water_level", WATER_OPTS);
    if (open === "more") {
      expand =
        row("Intensity", "clean_intensity", INTENSITY_OPTS) +
        row("Edge mop", "edge", EDGE_OPTS, mops ? "" : "dim") +
        `<button class="toggle" type="button" data-act="seq" aria-pressed="${sequential && c.seq}"${
          sequential ? "" : " disabled"
        }>Vacuum first, then mop</button>`;
    }
    this._put(
      this._els.job,
      `<div class="sec-h"><span>Settings${title ? ` · ${title}` : ""}</span>${link}</div>` +
        segHtml("set", "clean_mode", MODE_OPTS, c.clean_mode) +
        `<div class="row2">${segHtml("set", "clean_times", PASSES_OPTS, c.clean_times)}` +
        chip("fan", "Suction", fans, c.fan_speed, vacuums) +
        chip("water", "Water", WATER_OPTS, c.water_level, mops) +
        `<button class="vchip more${moreSet ? " set" : ""}${open === "more" ? " open" : ""}" type="button"` +
        ` data-act="open" data-v="more" aria-expanded="${open === "more"}" title="More settings"` +
        ` aria-label="More settings"><ha-icon icon="mdi:dots-horizontal"></ha-icon></button></div>` +
        expand
    );
  }

  _renderLocal() {
    const zones = this._mode === "zones";
    this._renderRooms();
    this._renderJob();
    this._els.settings.hidden = !zones;
    if (zones) this._syncZoneSelects();
    this._syncControls();
  }

  _toggleRoom(id) {
    const i = this._sel.indexOf(id);
    if (i >= 0) this._sel.splice(i, 1);
    else this._sel.push(id);
    if (i >= 0 && this._scope === id) this._scope = null;
    this._renderOverlay(); // refresh pins + order numbers on the map
    this._renderLocal();
  }

  // Resolve a tap on the live map to a room (server-side hit-test against the room mask) and
  // toggle it. No client-side geometry needed — the integration owns the mask + transforms.
  async _resolveRoomTap(nx, ny) {
    if (!this._hass) return;
    let rid = null;
    try {
      const r = await this._hass.callService(
        "robovac_mqtt",
        "room_at_point",
        { x: nx, y: ny },
        { entity_id: this._config.vacuum },
        false,
        true
      );
      // Entity-service responses are keyed by entity_id, e.g.
      // { response: { "vacuum.alfred": { room_id, room_name } } } — unwrap that
      // (with a direct / first-value fallback just in case).
      const resp = (r && r.response) || {};
      const entry =
        resp[this._config.vacuum] ||
        (resp.room_id !== undefined ? resp : Object.values(resp)[0]) ||
        {};
      // room_id is -1 (or absent) off the map; 0 is a real room on some robots.
      const raw = Number(entry.room_id);
      rid = Number.isInteger(raw) && raw >= 0 ? raw : null;
    } catch (err) {
      this._setStatus(`Tap lookup failed: ${err && err.message ? err.message : err}`);
      return;
    }
    // Only real, listed rooms are selectable; background/unmapped pixels resolve to nothing.
    const active = this._activeMap();
    const room =
      rid === null
        ? null
        : this._lastRooms.find((r) => r.id === `${active}:${rid}` || r.id === String(rid));
    if (!room) {
      this._setStatus("No room there — tap inside a room.");
      return;
    }
    const key = room.id;
    this._roomPins[key] = { nx, ny };
    this._toggleRoom(key);
    if (this._sel.includes(key)) {
      this._setStatus(`${room.name} added`);
    } else {
      delete this._roomPins[key];
      this._renderOverlay();
      this._setStatus(`${room.name} removed`);
    }
  }

  // --- map switch ----------------------------------------------------------------------------
  // Resolve a per-vacuum sensor by DEVICE SIBLING (same device as the vacuum), then fall back to
  // the slug-based id — the same robustness as _resolveMapSwitchEntity(), so a renamed /
  // area-prefixed setup still resolves. Returns an entity id, or null.
  _resolveSiblingEntity(domain, suffix) {
    const hass = this._hass;
    const vac = this._config && this._config.vacuum;
    if (!hass || !vac) return null;
    const ents = hass.entities || {};
    const devId = ents[vac] && ents[vac].device_id;
    if (devId) {
      for (const [eid, e] of Object.entries(ents)) {
        if (e && e.device_id === devId && eid.startsWith(`${domain}.`) && eid.endsWith(suffix)) return eid;
      }
    }
    const slug = vac.split(".")[1] || "";
    const guess = `${domain}.${slug}${suffix}`;
    return hass.states && hass.states[guess] ? guess : null;
  }

  // Resolve the fork's per-vacuum Switch Map select. Naming is NOT reliable (the select's
  // entity_id slug can differ from the vacuum's — e.g. an area-prefixed camera/device), so
  // prefer the registry device-sibling (same device as the vacuum, like the VA backend),
  // then fall back to a slug guess, then to a lone select.*_switch_map if there is exactly one.
  _resolveMapSwitchEntity() {
    const hass = this._hass;
    if (!hass) return null;
    const vac = this._config.vacuum;
    const ents = hass.entities || {};
    const vreg = ents[vac];
    const devId = vreg && vreg.device_id;
    if (devId) {
      for (const [eid, e] of Object.entries(ents)) {
        if (!e || e.device_id !== devId || !eid.startsWith("select.")) continue;
        if (eid.endsWith("_switch_map")) return eid;
        const st = hass.states[eid];
        const fn = st && st.attributes && st.attributes.friendly_name;
        if (fn && /switch map/i.test(fn)) return eid;
      }
    }
    const slug = (vac || "").split(".")[1] || "";
    if (slug && hass.states[`select.${slug}_switch_map`]) return `select.${slug}_switch_map`;
    const all = Object.keys(hass.states).filter((e) => e.startsWith("select.") && e.endsWith("_switch_map"));
    return all.length === 1 ? all[0] : null;
  }

  // Resolve the fork's per-vacuum Switch Map select; usable only when it resolves, is
  // available, and offers >1 map. With floor buttons it backs their "Load this map" action;
  // without them it shows as a compact picker. Picking fires select.select_option (the fork
  // turns that into a map_load).
  _syncMapSwitch() {
    const hass = this._hass;
    const eid = this._resolveMapSwitchEntity();
    const st = eid && hass.states[eid];
    const opts = (st && st.attributes && st.attributes.options) || [];
    const avail = !!st && st.state !== "unknown" && st.state !== "unavailable";
    if (!st || !avail || opts.length < 2) {
      this._mapSwitchEntity = null;
      this._mapSwitchPending = null;
      this._els.mapswitch.disabled = false;
      this._els.mapbar.hidden = true;
      return;
    }
    this._mapSwitchEntity = eid;
    this._els.mapbar.hidden = this._floors().length > 1;
    const sig = opts.join("\n");
    if (sig !== this._mapSwitchSig) {
      this._els.mapswitch.innerHTML = opts.map((o) => `<option value="${esc(o)}">${esc(o)}</option>`).join("");
      this._mapSwitchSig = sig;
    }
    // Debounce: while a pick is in flight, keep the dropdown disabled + showing the target
    // until the active map reflects it (or an 8s timeout), then resume live-syncing its value.
    if (this._mapSwitchPending != null) {
      const settled = st.state === this._mapSwitchPending || Date.now() - this._mapSwitchPendingAt > 8000;
      if (!settled) {
        this._els.mapswitch.disabled = true;
        if (this._els.mapswitch.value !== this._mapSwitchPending) this._els.mapswitch.value = this._mapSwitchPending;
        return;
      }
      this._mapSwitchPending = null;
      this._els.mapswitch.disabled = false;
    }
    if (this._els.mapswitch.value !== st.state) this._els.mapswitch.value = st.state;
  }

  // --- per-hass-update sync (header, map, rooms, settings, status) ---------------------------
  _syncDynamic() {
    const hass = this._hass;
    if (!hass || !this._built) return;

    const active = this._activeMap();
    if (active && active !== this._lastActiveMap) {
      if (this._lastActiveMap) {
        this._zones = []; // old-map frame — drop drawn zones so nothing stale dispatches
        this._drag = null;
        this._renderOverlay();
      }
      this._lastActiveMap = active;
    }
    this._syncSegments();
    this._syncMapSwitch();
    this._syncNav();
    this._syncMap();

    const rooms = this._rooms();
    const idKey = rooms.map((r) => r.id).join(",");
    if (idKey !== this._roomIdKey) {
      const ids = new Set(rooms.map((r) => r.id));
      // drop selection/pins for rooms that no longer exist (ids are numeric; object keys
      // are strings, so coerce before the Set check)
      this._sel = this._sel.filter((id) => ids.has(id));
      for (const k of Object.keys(this._roomPins)) if (!ids.has(k)) delete this._roomPins[k];
      if (!ids.has(this._scope)) this._scope = null;
      this._roomIdKey = idKey;
      this._renderOverlay();
    }
    this._lastRooms = rooms;

    this._renderLocal();
  }

  _syncControls() {
    const zones = this._mode === "zones";
    const n = zones ? this._zones.length : this._sel.length;
    const unit = zones ? "zone" : "room";
    this._els.clean.disabled = n === 0 || this._dispatching;
    this._put(
      this._els.clean,
      `<ha-icon icon="mdi:play"></ha-icon><span>${n ? `Clean ${n} ${unit}${n > 1 ? "s" : ""}` : "Clean"}</span>`
    );
    if (!this._statusSticky) this._els.status.textContent = this._summary();
  }

  _summary() {
    if (this._mode === "zones") {
      const n = this._zones.length;
      return n ? `${n}/${MAX_ZONES} zones · ${this._cleanTimes}×` : "";
    }
    if (!this._sel.length) {
      return this._hasCamera() && !this._els.img.hidden ? "Tap rooms on the map or in the list." : "Tap rooms to select.";
    }
    const names = this._sel.map((id) => (this._lastRooms.find((r) => r.id === id) || { name: id }).name);
    const c = this._effective(this._jobCfg);
    const parts = [];
    if (c.clean_mode) parts.push(c.clean_mode === MOP_AFTER_VACUUM ? "Vacuum, then mop" : optLabel(MODE_OPTS, c.clean_mode));
    if (c.clean_times > 1) parts.push(`${c.clean_times}×`);
    if (c.fan_speed) parts.push(`Suction ${optLabel(this._fanOptions(), c.fan_speed)}`);
    if (c.water_level) parts.push(`Water ${optLabel(WATER_OPTS, c.water_level)}`);
    if (c.clean_intensity) parts.push(`Intensity ${optLabel(INTENSITY_OPTS, c.clean_intensity)}`);
    if (c.edge) parts.push(`Edge mop ${optLabel(EDGE_OPTS, c.edge)}`);
    const differ = this._sel.filter((id) => this._roomCfg[id]).length;
    if (differ) parts.push(differ > 1 ? `${differ} rooms differ` : "1 room differs");
    return `${names.join(" → ")} · ${parts.join(" · ") || "default settings"}`;
  }

  _setStatus(msg) {
    this._statusSticky = !!msg;
    this._els.status.textContent = msg;
    if (msg) {
      clearTimeout(this._statusTimer);
      this._statusTimer = setTimeout(() => {
        this._statusSticky = false;
        this._syncControls();
      }, 4000);
    }
  }

  _clearAll() {
    if (this._mode === "zones") {
      this._zones = [];
      this._drag = null;
    } else {
      this._sel = [];
      this._scope = null;
      this._roomPins = {};
    }
    this._renderOverlay();
    this._setStatus("");
    this._renderLocal();
  }

  // --- overlay render -------------------------------------------------------------------------
  _renderOverlay() {
    if (!this._els) return;
    if (this._mode === "rooms") {
      // numbered pins for rooms picked on the map (list-picked rooms have no pin)
      const parts = [];
      this._sel.forEach((id, i) => {
        const p = this._roomPins[id];
        if (!p) return;
        const x = p.nx * 100, y = p.ny * 100;
        parts.push(`<circle class="pin" cx="${x}%" cy="${y}%" r="11" />`);
        parts.push(`<text class="pinnum" x="${x}%" y="${y}%" dy="4">${i + 1}</text>`);
      });
      this._els.overlay.innerHTML = parts.join("");
      return;
    }
    const parts = [];
    this._zones.forEach((z, i) => {
      const x = z.x0 * 100, y = z.y0 * 100, w = (z.x1 - z.x0) * 100, h = (z.y1 - z.y0) * 100;
      parts.push(`<rect class="zone" x="${x}%" y="${y}%" width="${w}%" height="${h}%" />`);
      parts.push(`<text class="num" x="${x}%" y="${y}%" dx="6" dy="16">${i + 1}</text>`);
    });
    if (this._drag) {
      const d = this._drag;
      const x = Math.min(d.x0, d.x1) * 100, y = Math.min(d.y0, d.y1) * 100;
      const w = Math.abs(d.x1 - d.x0) * 100, h = Math.abs(d.y1 - d.y0) * 100;
      parts.push(`<rect class="draft" x="${x}%" y="${y}%" width="${w}%" height="${h}%" />`);
    }
    this._els.overlay.innerHTML = parts.join("");
  }

  // --- dispatch -------------------------------------------------------------------------------
  _clean() {
    if (this._dispatching) return;
    if (this._mode === "zones") this._cleanZones();
    else this._cleanRooms();
  }

  async _cleanZones() {
    if (!this._hass || this._zones.length === 0) return;
    const zones = this._zones.map((z) => [z.x0, z.y0, z.x1, z.y1]);
    const n = zones.length;
    this._dispatching = true;
    this._syncControls();
    try {
      await this._hass.callService("vacuum", "send_command", {
        entity_id: this._config.vacuum,
        command: "zone_clean",
        params: { zones, clean_times: this._cleanTimes },
      });
      this._zones = [];
      this._renderOverlay();
      this._setStatus(`Sent ${n} zone${n > 1 ? "s" : ""} • passes ${this._cleanTimes}`);
    } catch (err) {
      this._setStatus(`Failed: ${err && err.message ? err.message : err}`);
    } finally {
      this._dispatching = false;
      this._renderLocal();
    }
  }

  async _cleanRooms() {
    if (!this._hass || this._sel.length === 0) return;
    const rooms = this._sel.map((id) => {
      const c = this._effective(this._cfg(id));
      const r = { id };
      if (c.clean_mode) r.clean_mode = c.clean_mode;
      if (c.fan_speed) r.fan_speed = c.fan_speed;
      if (c.water_level) r.water_level = c.water_level;
      if (c.clean_intensity) r.clean_intensity = c.clean_intensity;
      if (c.clean_times > 1) r.clean_times = c.clean_times;
      if (c.edge === "on") r.edge_mopping = true;
      else if (c.edge === "off") r.edge_mopping = false;
      return r;
    });
    const n = rooms.length;
    // Any customization → send the rich per-room payload (CUSTOMIZE). Otherwise a plain
    // room_ids list → a GENERAL clean (matches the integration's own "don't force CUSTOMIZE" rule).
    const hasCustom = rooms.some((r) => Object.keys(r).length > 1);
    const params = hasCustom ? { rooms } : { room_ids: [...this._sel] };
    this._dispatching = true;
    this._syncControls();
    try {
      await this._hass.callService("vacuum", "send_command", {
        entity_id: this._config.vacuum,
        command: "room_clean",
        params,
      });
      this._sel = [];
      this._scope = null;
      this._roomPins = {};
      this._renderOverlay();
      this._setStatus(`Sent ${n} room${n > 1 ? "s" : ""}${hasCustom ? " • custom settings" : ""}`);
    } catch (err) {
      this._setStatus(`Failed: ${err && err.message ? err.message : err}`);
    } finally {
      this._dispatching = false;
      this._renderLocal();
    }
  }

  static getStubConfig(hass) {
    const states = (hass && hass.states) || {};
    const pick = (domain, pred) =>
      Object.keys(states).find((e) => e.startsWith(domain + ".") && (!pred || pred(e)));
    const vacuum = pick("vacuum") || "vacuum.robot";
    const camera = pick("camera", (e) => e.endsWith("_map")) || pick("camera") || "camera.robot_map";
    return { vacuum, camera }; // selects auto-discovered from the vacuum slug
  }

  static getConfigElement() {
    return document.createElement("eufy-clean-card-editor");
  }
}

defineOnce("eufy-clean-card", EufyCleanCard);

// Backward-compat alias: existing `type: custom:zone-clean-card` dashboards keep working and open
// in ZONES mode. Same card, different default — a distinct subclass is required because a custom
// element constructor can only be registered under one tag name.
class ZoneCleanCard extends EufyCleanCard {
  get _defaultMode() {
    return "zones";
  }
}
defineOnce("zone-clean-card", ZoneCleanCard);

/* ------------------------------------------------------------------------------------------
 * Visual config editor — vanilla, no Lit, no dependencies.
 * ---------------------------------------------------------------------------------------- */
class EufyCleanCardEditor extends HTMLElement {
  setConfig(config) {
    this._config = Object.assign({}, config);
    if (this._built && !this._emitting) this._fill();
  }

  set hass(hass) {
    this._hass = hass;
    if (!this._built) this._build();
  }

  _list(domain) {
    const s = (this._hass && this._hass.states) || {};
    return Object.keys(s)
      .filter((e) => e.startsWith(domain + "."))
      .sort();
  }

  _build() {
    if (!this._hass || !this._config) return;
    const opt = (list, sel) =>
      ['<option value="">— choose —</option>']
        .concat(list.map((e) => `<option value="${esc(e)}"${e === sel ? " selected" : ""}>${esc(e)}</option>`))
        .join("");
    const modeOpt = (sel) =>
      [["rooms", "Rooms"], ["zones", "Zones"]]
        .map(([v, l]) => `<option value="${v}"${v === sel ? " selected" : ""}>${l}</option>`)
        .join("");
    const picks = this._list("select");
    this.innerHTML = `
      <style>
        .ecce { display: flex; flex-direction: column; gap: 12px; padding: 4px 2px; }
        .ecce label.fld { font-size: 0.85rem; font-weight: 500; display: block; margin-bottom: 2px; }
        .ecce select, .ecce input[type=text] { width: 100%; padding: 7px 8px; box-sizing: border-box;
          border: 1px solid var(--divider-color, #ccc); border-radius: 6px;
          background: var(--card-background-color, #fff); color: var(--primary-text-color, #000); }
        .ecce .hint { font-size: 0.75rem; color: var(--secondary-text-color, #888); margin-top: 2px; }
        .ecce .picks { display: flex; flex-direction: column; gap: 4px; max-height: 180px; overflow: auto;
          border: 1px solid var(--divider-color, #ccc); border-radius: 6px; padding: 8px; }
        .ecce .picks label { font-weight: 400; font-size: 0.85rem; display: flex; gap: 8px; align-items: center; margin: 0; }
      </style>
      <div class="ecce">
        <div><label class="fld">Vacuum (required)</label>
          <select class="f-vacuum">${opt(this._list("vacuum"), this._config.vacuum)}</select></div>
        <div><label class="fld">Map camera (needed for Zones, map taps + the backdrop)</label>
          <select class="f-camera">${opt(this._list("camera"), this._config.camera)}</select></div>
        <div><label class="fld">Default mode</label>
          <select class="f-mode">${modeOpt(this._config.mode || "rooms")}</select></div>
        <div><label class="fld">Title</label>
          <input type="text" class="f-title" placeholder="Vacuum name" value="${(this._config.title || "").replace(/"/g, "&quot;")}" /></div>
        <div>
          <label class="fld">Zones: setting selects</label>
          <div class="picks">${
            picks
              .map((e) => {
                const on = (this._config.selects || []).includes(e);
                return `<label><input type="checkbox" value="${e}"${on ? " checked" : ""}/> ${e}</label>`;
              })
              .join("") || '<span class="hint">No select entities found.</span>'
          }</div>
          <div class="hint">Leave all unchecked to auto-discover the vacuum's selects. (Zones mode only.)</div>
        </div>
      </div>
    `;
    this.querySelector(".f-vacuum").addEventListener("change", () => this._changed());
    this.querySelector(".f-camera").addEventListener("change", () => this._changed());
    this.querySelector(".f-mode").addEventListener("change", () => this._changed());
    this.querySelector(".f-title").addEventListener("input", () => this._changed());
    this.querySelectorAll(".picks input[type=checkbox]").forEach((cb) =>
      cb.addEventListener("change", () => this._changed())
    );
    this._built = true;
  }

  _fill() {
    const v = this.querySelector(".f-vacuum"); if (v) v.value = this._config.vacuum || "";
    const c = this.querySelector(".f-camera"); if (c) c.value = this._config.camera || "";
    const m = this.querySelector(".f-mode"); if (m) m.value = this._config.mode || "rooms";
    // title + checkboxes intentionally left untouched to avoid cursor/scroll jumps
  }

  _changed() {
    const val = (q) => {
      const el = this.querySelector(q);
      return el ? el.value : "";
    };
    const cfg = Object.assign({}, this._config);
    cfg.vacuum = val(".f-vacuum");
    const cam = val(".f-camera");
    if (cam) cfg.camera = cam; else delete cfg.camera;
    const mode = val(".f-mode");
    if (mode && mode !== "rooms") cfg.mode = mode; else delete cfg.mode;
    const t = val(".f-title").trim();
    if (t) cfg.title = t; else delete cfg.title;
    const checked = Array.from(this.querySelectorAll(".picks input:checked")).map((c) => c.value);
    if (checked.length) cfg.selects = checked; else delete cfg.selects;
    this._config = cfg;
    this._emitting = true;
    this.dispatchEvent(new CustomEvent("config-changed", { detail: { config: cfg }, bubbles: true, composed: true }));
    this._emitting = false;
  }
}
defineOnce("eufy-clean-card-editor", EufyCleanCardEditor);

// True when `entityId` is a robovac_mqtt vacuum — used to auto-suggest this card in HA
// 2026.6+'s entity-first card picker. Prefer the frontend entity registry's platform;
// fall back to the fork's characteristic companion entities (the map camera / Active Map
// sensor on the same slug) so a stock vacuum on someone else's setup is never suggested.
function isForkVacuum(hass, entityId) {
  if (!hass || typeof entityId !== "string" || !entityId.startsWith("vacuum.")) return false;
  const reg = hass.entities && hass.entities[entityId];
  if (reg && reg.platform) return reg.platform === "robovac_mqtt";
  const slug = entityId.split(".")[1] || "";
  const st = hass.states || {};
  return !!(st[`camera.${slug}_map`] || st[`sensor.${slug}_active_map`]);
}

window.customCards = window.customCards || [];
if (!window.customCards.some((c) => c.type === "eufy-clean-card")) window.customCards.push({
  type: "eufy-clean-card",
  name: "Eufy Clean Card",
  description: "Clean rooms with per-room settings (tap them on the map), or draw zones (Eufy — jeppesens/eufy-clean).",
  // HA 2026.6+ "By entity" card picker: suggest this card (pre-filled with the vacuum +
  // its map camera when present) for a robovac_mqtt vacuum. Ignored on older HA.
  getEntitySuggestion: (hass, entityId) => {
    if (!isForkVacuum(hass, entityId)) return null;
    const slug = entityId.split(".")[1] || "";
    const cam = `camera.${slug}_map`;
    const config = { type: "custom:eufy-clean-card", vacuum: entityId };
    if (hass.states && hass.states[cam]) config.camera = cam;
    return { config };
  },
});
console.info(
  "%c EUFY-CLEAN-CARD %c rooms + zones ",
  "background:#3b82f6;color:#fff;border-radius:3px 0 0 3px;padding:2px 4px",
  "background:#222;color:#fff;border-radius:0 3px 3px 0;padding:2px 4px"
);
