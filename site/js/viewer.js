/**
 * High-DPI interactive vector dissection stage.
 *
 * Crafted after dodecagon/dodecagon-motion.svg & pentagon-30/pentagon-30.svg:
 *  - Four clean viewing modes for every exact dissection:
 *      1. "full"     — complete static plate (click any part to spotlight)
 *      2. "single"   — isolated single part over quiet blueprint outlines
 *      3. "ensemble" — full symmetry-generator choreography with timeline scrub
 *      4. "pair"     — exact relative isometry g_j o g_i^{-1} between any two parts
 *  - Rock-steady outer regular n-gon frame; adaptive strokes (delicate white
 *    seams, crisp #172C42 cloisonne hairlines, or filament-safe fine seams).
 *  - Authentic Euclidean motion cues: marked rotation centers (#234B62 + white
 *    halo), sweeping circular arcs around off-center pivots, dashed mirror axes
 *    (#365670), directional glide-reflection slide arrows, and soft source
 *    lightening so moving copies lift effortlessly from their origin.
 */

import { computeSmartColors, getConstructionVisual, mixWithWhite, mixOklabHex } from "./palette.js";
import {
  buildChoreography,
  evalChoreography,
  computeRelIsometry,
  applyRelIsoPoint,
  relIsoAffine2D,
  ease5,
} from "./choreography.js";

const COMP_PALETTE = [
  "#D34754", "#1B9488", "#E0A22E", "#6E5CC0", "#266294",
  "#C45982", "#4D8C54", "#D87338", "#183F67", "#8C4A68",
];

const BG_COLOR = "#FCFBF7";
const VELLUM_GHOST = "#F2EFE7";
const VELLUM_LINE = "#BAC4CC";

const clamp = (v, lo = 0, hi = 1) => Math.max(lo, Math.min(hi, v));

function fmtNum(v, digits = 2) {
  const r = Math.abs(v) < 5e-4 ? 0 : v;
  return r.toFixed(digits).replace(/\.?0+$/, "");
}

/**
 * Human-readable bilingual mathematical description of the exact relative isometry
 * g_dst o g_src^{-1} between two parts.
 */
export function formatRelIsometry(mFrom, mTo, lang = "en") {
  const zh = lang === "zh";
  if (!mFrom || !mTo) return "";
  const iso = computeRelIsometry(mFrom, mTo);
  if (iso.type === "trans") {
    if (iso.len < 1e-4) return zh ? "恒等变换" : "Identity";
    const vx = fmtNum(iso.vx, 3), vy = fmtNum(iso.vy, 3), L = fmtNum(iso.len, 3);
    return zh
      ? `平移 $(${vx},\\, ${vy})$, 距离 $${L}$`
      : `Translation by $(${vx},\\, ${vy})$, length $${L}$`;
  }
  if (iso.type === "rot") {
    const deg = fmtNum(iso.deg, 1);
    const sign = iso.deg > 0 ? "+" : "";
    if (iso.centerDist < 1e-3) {
      return zh ? `绕中心旋转 $${sign}${deg}^\\circ$` : `Rotation by $${sign}${deg}^\\circ$ about the center`;
    }
    const cx = fmtNum(iso.cx, 3), cy = fmtNum(iso.cy, 3);
    return zh
      ? `绕偏心旋心 $(${cx},\\, ${cy})$ 旋转 $${sign}${deg}^\\circ$`
      : `Rotation by $${sign}${deg}^\\circ$ about $(${cx},\\, ${cy})$`;
  }
  const ang = fmtNum(iso.angleDeg, 1);
  if (iso.type === "refl") {
    if (iso.axisDist < 1e-3) {
      return zh ? `沿过中心的 $${ang}^\\circ$ 镜轴反射` : `Reflection across the $${ang}^\\circ$ axis through the center`;
    }
    const d = fmtNum(iso.axisDist, 3);
    return zh ? `沿 $${ang}^\\circ$ 镜轴反射 (距中心 $${d}$)` : `Reflection across the $${ang}^\\circ$ axis (offset $${d}$)`;
  }
  const sl = fmtNum(Math.abs(iso.slide), 3);
  return zh
    ? `沿 $${ang}^\\circ$ 轴滑移反射, 滑移距离 $${sl}$`
    : `Glide reflection along the $${ang}^\\circ$ axis, slide $${sl}$`;
}

function applyMotion2D(pt, m) {
  let x = pt[0], y = pt[1];
  if (m.reflect) y = -y;
  const rad = ((m.deg || 0) * Math.PI) / 180;
  const ca = Math.cos(rad), sa = Math.sin(rad);
  return [ca * x - sa * y + (m.tx || 0), sa * x + ca * y + (m.ty || 0)];
}

function pointInPoly(px, py, poly) {
  let inside = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const xi = poly[i][0], yi = poly[i][1];
    const xj = poly[j][0], yj = poly[j][1];
    const intersect = (yi > py) !== (yj > py) && px < ((xj - xi) * (py - yi)) / (yj - yi + 1e-15) + xi;
    if (intersect) inside = !inside;
  }
  return inside;
}

function computePolyCentroidArea(poly) {
  let a = 0, cx = 0, cy = 0;
  for (let i = 0, n = poly.length; i < n; i++) {
    const p = poly[i], q = poly[(i + 1) % n];
    const cr = p[0] * q[1] - q[0] * p[1];
    a += cr;
    cx += (p[0] + q[0]) * cr;
    cy += (p[1] + q[1]) * cr;
  }
  const absA = Math.abs(0.5 * a);
  if (absA <= 1e-12) return [poly[0][0], poly[0][1], 0];
  return [cx / (3 * a), cy / (3 * a), absA];
}

export class DissectionViewer {
  constructor(canvas, opts = {}) {
    this.canvas = canvas;
    this.ctx = canvas.getContext("2d");
    this.onSelectPart = opts.onSelectPart || (() => {});
    this.onAnimProgress = opts.onAnimProgress || (() => {});
    this.onStageChange = opts.onStageChange || (() => {});
    this.compact = Boolean(opts.compact);

    this.geom = null;
    this.visual = { stroke: "white", strokePx: 0.95, ghost: "pastel" };
    this.paletteKey = "default";
    this.ghostOverride = null; // null -> use visual.ghost, or "pastel" | "vellum"

    this.renderedParts = [];
    this.partPaths = [];
    this.partBBoxes = [];
    this.partCenters = [];
    this.partAnchors = []; // centroid of largest polygon of each part (clean arc/spoke target)
    this.partColors = [];
    this.ghostColors = [];
    this.outerPath = null;
    this.choreography = null;

    this.selectedPart = null;
    this.colorByComponent = false;

    // Modes: "full" | "single" | "ensemble" | "pair"
    this.viewMode = "full";
    this.animMode = "ensemble"; // kept synced with viewMode ("pair" vs "ensemble")
    this.animSrc = 0;
    this.animDst = 1;
    this.animProgress = 0;
    this.animPlaying = false;
    this.animLoopAll = true;
    this.animActive = false;
    this._raf = null;
    this._lastTs = 0;
    this._lastStageKey = "";

    // Offscreen caches
    this._staticCanvas = null;
    this._staticKey = "";
    this._ghostCanvas = null;
    this._ghostKey = "";

    // Zoom & pan
    this.zoom = 1;
    this.panX = 0;
    this.panY = 0;
    this._dragging = false;
    this._dragMoved = false;
    this._dragStart = null;
    this._ac = new AbortController();

    this._bindEvents();
  }

  destroy() {
    this.stopAnimation();
    this._ac.abort();
  }

  setGeometry(geom) {
    this.stopAnimation();
    this.geom = geom;
    this.paletteKey = "default";
    this.selectedPart = null;
    this.viewMode = "full";
    this.animMode = "ensemble";
    this.zoom = 1;
    this.panX = 0;
    this.panY = 0;
    this.animSrc = 0;
    this.animDst = geom && geom.motions.length > 1 ? 1 : 0;
    this.animActive = false;
    this.animProgress = 0;
    this._lastStageKey = "";
    this._staticKey = "";
    this._ghostKey = "";
    this._precomputeParts();
    if (this.choreography && this.choreography.seeds.length > 0) {
      this.animSrc = this.choreography.seeds[0];
      const firstMove = this.choreography.acts[0]?.moves[0];
      if (firstMove && firstMove.from === this.animSrc) {
        this.animDst = firstMove.to;
      } else if (geom && geom.motions.length > 1) {
        this.animDst = (this.animSrc + 1) % geom.motions.length;
      }
    }
    this.render();
  }

  _precomputeParts() {
    this.renderedParts = [];
    this.partPaths = [];
    this.partBBoxes = [];
    this.partCenters = [];
    this.partAnchors = [];
    this.partColors = [];
    this.ghostColors = [];
    this.outerPath = null;
    this.choreography = null;
    if (!this.geom) return;

    this.visual = getConstructionVisual(this.geom);
    const k = this.geom.motions.length;
    for (let i = 0; i < k; i++) {
      const m = this.geom.motions[i];
      let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
      let areaSum = 0, cx = 0, cy = 0;
      let bestArea = -1, ax = 0, ay = 0;
      const p2d = new Path2D();
      const polys = this.geom.prototype.map((poly) => {
        const wPoly = poly.map((pt, j) => {
          const w = applyMotion2D(pt, m);
          if (w[0] < minX) minX = w[0];
          if (w[0] > maxX) maxX = w[0];
          if (w[1] < minY) minY = w[1];
          if (w[1] > maxY) maxY = w[1];
          if (j === 0) p2d.moveTo(w[0], w[1]);
          else p2d.lineTo(w[0], w[1]);
          return w;
        });
        p2d.closePath();
        const [pcx, pcy, pa] = computePolyCentroidArea(wPoly);
        if (pa > 1e-12) {
          cx += pcx * pa;
          cy += pcy * pa;
          areaSum += pa;
          if (pa > bestArea) { bestArea = pa; ax = pcx; ay = pcy; }
        }
        return wPoly;
      });
      if (areaSum > 1e-12) { cx /= areaSum; cy /= areaSum; }
      else { cx = 0.5 * (minX + maxX); cy = 0.5 * (minY + maxY); ax = cx; ay = cy; }
      this.renderedParts.push(polys);
      this.partPaths.push(p2d);
      this.partBBoxes.push([minX, maxX, minY, maxY]);
      this.partCenters.push([cx, cy]);
      this.partAnchors.push([ax, ay]);
    }

    const oPath = new Path2D();
    const out = this.geom.outer;
    for (let j = 0; j < out.length; j++) {
      if (j === 0) oPath.moveTo(out[j][0], out[j][1]);
      else oPath.lineTo(out[j][0], out[j][1]);
    }
    oPath.closePath();
    this.outerPath = oPath;

    this._refreshColors();
    this.choreography = buildChoreography(this.geom, this.partCenters);
  }

  _refreshColors() {
    if (!this.geom) return;
    this.partColors = computeSmartColors(this.geom, this.renderedParts, this.paletteKey);
    this.ghostColors = this.partColors.map((hex) => mixWithWhite(hex, 0.87));
    this._staticKey = "";
    this._ghostKey = "";
  }

  getDefaultSeed() {
    return this.choreography?.seeds?.[0] ?? 0;
  }

  getGhostMode() {
    return this.ghostOverride || this.visual.ghost || "pastel";
  }

  setGhostStyle(style) {
    this.ghostOverride = style === "vellum" || style === "pastel" ? style : null;
    this._staticKey = "";
    this._ghostKey = "";
    this.render();
  }

  setPaletteKey(key) {
    this.paletteKey = key === "alt" ? "alt" : "default";
    this._refreshColors();
    this.render();
  }

  setViewMode(mode) {
    this.stopAnimation();
    this._lastStageKey = "";
    if (mode === "single") {
      this.viewMode = "single";
      this.animMode = "ensemble";
      this.animActive = false;
      this.animProgress = 0;
      if (this.selectedPart === null) this.selectedPart = this.getDefaultSeed();
      this.render();
      this.onSelectPart(this.selectedPart);
      this.onStageChange(null);
      return;
    }
    if (mode === "pair") {
      this.viewMode = "pair";
      this.animMode = "pair";
      this.animProgress = 0;
      this.animActive = true;
      this.selectedPart = this.animSrc;
      this.render();
      this.onStageChange(null);
      return;
    }
    if (mode === "ensemble") {
      this.viewMode = "ensemble";
      this.animMode = "ensemble";
      this.selectedPart = null;
      this.animActive = true;
      this.render();
      return;
    }
    // "full"
    this.viewMode = "full";
    this.animMode = "ensemble";
    this.selectedPart = null;
    this.animActive = false;
    this.animProgress = 0;
    this.render();
    this.onSelectPart(null);
    this.onStageChange(null);
  }

  setAnimMode(mode) {
    this.setViewMode(mode === "pair" ? "pair" : "ensemble");
  }

  selectPart(partIdx) {
    if (!this.geom) return;
    if (partIdx === null || partIdx < 0 || partIdx >= this.geom.motions.length) {
      this.selectedPart = null;
      if (this.viewMode === "single") this.viewMode = "full";
    } else {
      this.selectedPart = partIdx;
      this.viewMode = "single";
    }
    this.animActive = false;
    this.animProgress = 0;
    this.stopAnimation();
    this.render();
    this.onSelectPart(this.selectedPart);
    this.onStageChange(null);
  }

  setColorByComponent(enabled) {
    this.colorByComponent = Boolean(enabled);
    this._staticKey = "";
    this.render();
  }

  setMotionPair(src, dst) {
    if (!this.geom) return;
    const k = this.geom.motions.length;
    this.viewMode = "pair";
    this.animMode = "pair";
    this.animSrc = ((src % k) + k) % k;
    this.animDst = ((dst % k) + k) % k;
    this.selectedPart = this.animSrc;
    this.animActive = true;
    this.render();
  }

  setMotionState(src, dst, u) {
    if (!this.geom) return;
    const k = this.geom.motions.length;
    this.viewMode = "pair";
    this.animMode = "pair";
    this.animSrc = ((src % k) + k) % k;
    this.animDst = ((dst % k) + k) % k;
    this.selectedPart = this.animSrc;
    this.animProgress = clamp(u);
    this.animActive = true;
    this.render();
    this.onAnimProgress(this.animProgress, this.animSrc, this.animDst);
  }

  setEnsembleProgress(u) {
    if (!this.geom) return;
    this.viewMode = "ensemble";
    this.animMode = "ensemble";
    this.selectedPart = null;
    this.animProgress = clamp(u);
    this.animActive = true;
    this.render();
    this.onAnimProgress(this.animProgress, this.animSrc, this.animDst);
  }

  setAnimProgress(u) {
    if (this.animMode === "pair") {
      this.animProgress = clamp(u);
      this.animActive = true;
      this.render();
      this.onAnimProgress(this.animProgress, this.animSrc, this.animDst);
      return;
    }
    this.setEnsembleProgress(u);
  }

  playEnsemble(loop = true) {
    if (!this.geom || this.geom.motions.length < 2 || !this.choreography) return;
    this.stopAnimation();
    this.viewMode = "ensemble";
    this.animMode = "ensemble";
    this.selectedPart = null;
    this.animLoopAll = loop;
    this.animActive = true;
    if (this.animProgress >= 0.995) this.animProgress = 0;
    this.animPlaying = true;
    this._lastTs = performance.now();
    const cycleSec = Math.max(4.5, this.choreography.totalSec);
    const tick = (ts) => {
      if (!this.animPlaying) return;
      const dt = Math.min(0.05, (ts - this._lastTs) / 1000);
      this._lastTs = ts;
      this.animProgress += dt / cycleSec;
      if (this.animProgress >= 1) {
        if (this.animLoopAll) {
          this.animProgress %= 1;
        } else {
          this.animProgress = 1;
          this.animPlaying = false;
        }
      }
      this.animActive = true;
      this.render();
      this.onAnimProgress(this.animProgress, this.animSrc, this.animDst);
      if (this.animPlaying) this._raf = requestAnimationFrame(tick);
    };
    this._raf = requestAnimationFrame(tick);
  }

  playMotion(src = 0, dst = 1, loopAll = false) {
    if (!this.geom || this.geom.motions.length < 2) return;
    if (this.animMode === "ensemble") {
      this.playEnsemble(true);
      return;
    }
    this.stopAnimation();
    this.viewMode = "pair";
    this.animSrc = src;
    this.animDst = dst;
    this.animLoopAll = loopAll;
    this.selectedPart = src;
    this.animActive = true;
    if (this.animProgress >= 0.995) this.animProgress = 0;
    this.animPlaying = true;
    this._lastTs = performance.now();
    const tick = (ts) => {
      if (!this.animPlaying) return;
      const dt = Math.min(0.05, (ts - this._lastTs) / 1000);
      this._lastTs = ts;
      this.animProgress += dt * 0.52;
      if (this.animProgress >= 1) {
        if (this.animLoopAll) {
          this.animProgress = 0;
          const k = this.geom.motions.length;
          this.animSrc = this.animDst;
          this.animDst = (this.animDst + 1) % k;
          this.selectedPart = this.animSrc;
        } else {
          this.animProgress = 1;
          this.animPlaying = false;
        }
      }
      this.render();
      this.onAnimProgress(this.animProgress, this.animSrc, this.animDst);
      if (this.animPlaying) this._raf = requestAnimationFrame(tick);
    };
    this._raf = requestAnimationFrame(tick);
  }

  stopAnimation() {
    this.animPlaying = false;
    if (this._raf) {
      cancelAnimationFrame(this._raf);
      this._raf = null;
    }
  }

  setZoom(factor) {
    this.zoom = Math.max(0.85, Math.min(8, factor));
    if (this.zoom <= 1.01) { this.panX = 0; this.panY = 0; }
    this.render();
  }

  resetView() {
    this.zoom = 1;
    this.panX = 0;
    this.panY = 0;
    this.setViewMode("full");
  }

  _getViewTransform(w, h) {
    const pad = this.compact ? 0.87 : 0.85;
    const scale = Math.min(w, h) * 0.5 * pad * this.zoom;
    return { scale, cx: w * 0.5 + this.panX, cy: h * 0.5 + this.panY };
  }

  _screenToWorld(sx, sy, w, h) {
    const { scale, cx, cy } = this._getViewTransform(w, h);
    return [(sx - cx) / scale, -(sy - cy) / scale];
  }

  _bindEvents() {
    const sig = { signal: this._ac.signal };
    this.canvas.addEventListener("pointerdown", (e) => {
      if (!this.geom) return;
      this._dragging = true;
      this._dragMoved = false;
      this._dragStart = { x: e.clientX, y: e.clientY, px: this.panX, py: this.panY };
      this.canvas.setPointerCapture(e.pointerId);
    }, sig);
    this.canvas.addEventListener("pointermove", (e) => {
      if (!this._dragging || !this._dragStart) return;
      const dx = e.clientX - this._dragStart.x;
      const dy = e.clientY - this._dragStart.y;
      if (Math.hypot(dx, dy) > 4) this._dragMoved = true;
      if (this._dragMoved && this.zoom > 1.02) {
        this.panX = this._dragStart.px + dx;
        this.panY = this._dragStart.py + dy;
        this.render();
      }
    }, sig);
    this.canvas.addEventListener("pointerup", (e) => {
      if (!this._dragging) return;
      this._dragging = false;
      if (!this._dragMoved && this.geom) {
        const rect = this.canvas.getBoundingClientRect();
        const sx = e.clientX - rect.left;
        const sy = e.clientY - rect.top;
        const [wx, wy] = this._screenToWorld(sx, sy, rect.width, rect.height);
        let hit = null;
        for (let i = 0; i < this.renderedParts.length; i++) {
          const bb = this.partBBoxes[i];
          if (bb && (wx < bb[0] || wx > bb[1] || wy < bb[2] || wy > bb[3])) continue;
          for (const poly of this.renderedParts[i]) {
            if (pointInPoly(wx, wy, poly)) { hit = i; break; }
          }
          if (hit !== null) break;
        }
        this.selectPart(hit === this.selectedPart ? null : hit);
      }
    }, sig);
    this.canvas.addEventListener("wheel", (e) => {
      if (!this.geom || this.compact) return;
      if (e.ctrlKey || e.metaKey) {
        e.preventDefault();
        this.setZoom(this.zoom * (e.deltaY < 0 ? 1.16 : 0.86));
      }
    }, { passive: false, signal: this._ac.signal });
  }

  _ensureOffscreen(prop, pw, ph) {
    if (!this[prop]) this[prop] = document.createElement("canvas");
    const c = this[prop];
    if (c.width !== pw || c.height !== ph) {
      c.width = pw;
      c.height = ph;
    }
    return c;
  }

  _seamSpec(scale) {
    const v = this.visual;
    const basePx = (this.compact ? 0.85 : 1.0) * (v.strokePx ?? 0.95);
    if (v.stroke === "ink") {
      return { mode: "ink", stroke: "#172C42", width: basePx / scale };
    }
    if (v.stroke === "soft-ink") {
      return { mode: "soft-ink", stroke: "rgba(23, 44, 66, 0.28)", width: basePx / scale };
    }
    if (v.stroke === "self") {
      return { mode: "self", stroke: null, width: basePx / scale };
    }
    return { mode: "white", stroke: "#FFFFFF", width: basePx / scale };
  }

  _strokePartPath(ctx, path, fillHex, seam, widthMult = 1.0) {
    if (seam.mode === "self") {
      ctx.strokeStyle = fillHex;
      ctx.lineWidth = seam.width * widthMult;
      ctx.stroke(path);
      return;
    }
    ctx.strokeStyle = seam.stroke;
    ctx.lineWidth = seam.width * widthMult;
    ctx.stroke(path);
  }

  _drawOuterBorder(ctx, scale) {
    ctx.save();
    ctx.strokeStyle = "#172C42";
    ctx.lineWidth = (this.compact ? 1.7 : 2.1) / scale;
    ctx.lineJoin = "round";
    ctx.stroke(this.outerPath);
    ctx.restore();
  }

  _ghostAppearance(partIdx, ghostMode) {
    if (ghostMode === "vellum") {
      return { fill: VELLUM_GHOST, stroke: VELLUM_LINE, strokeAlpha: 0.6 };
    }
    return { fill: this.ghostColors[partIdx] || "#ECEFF2", stroke: "#FFFFFF", strokeAlpha: 1 };
  }

  _renderStaticLayer(ctx, cssW, cssH, dpr) {
    const { scale, cx, cy } = this._getViewTransform(cssW, cssH);
    ctx.save();
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.fillStyle = BG_COLOR;
    ctx.fillRect(0, 0, cssW, cssH);

    ctx.translate(cx, cy);
    ctx.scale(scale, -scale);

    const k = this.geom.motions.length;
    const isPairAnim = this.animActive && this.animMode === "pair";
    const spotlight = isPairAnim ? this.animSrc : this.selectedPart;
    const isSingleSpotlight = spotlight !== null && !isPairAnim;
    const ghostMode = isSingleSpotlight ? "vellum" : this.getGhostMode();
    const seam = this._seamSpec(scale);
    const ghostLineW = (ghostMode === "vellum" ? 0.55 : Math.min(0.95, this.visual.strokePx ?? 0.9)) / scale;

    ctx.save();
    ctx.clip(this.outerPath);
    ctx.lineJoin = "round";
    ctx.lineCap = "round";

    // Draw background / non-focused parts first, then focused part on top so seams stay crisp
    for (let pass = 0; pass < 2; pass++) {
      for (let i = 0; i < k; i++) {
        const isFocused = spotlight === null || spotlight === i;
        if (pass === 0 && spotlight !== null && isFocused) continue;
        if (pass === 1 && (spotlight === null || !isFocused)) continue;

        const isTargetGhost = isPairAnim && i === this.animDst && this.animSrc !== this.animDst;
        const col = this.partColors[i] || "#1B9488";

        if (isPairAnim && i === this.animSrc) {
          const g = this._ghostAppearance(i, ghostMode);
          ctx.fillStyle = mixWithWhite(col, 0.72);
          ctx.fill(this.partPaths[i]);
          ctx.strokeStyle = g.stroke;
          ctx.lineWidth = ghostLineW;
          ctx.stroke(this.partPaths[i]);
          continue;
        }

        if (!isFocused) {
          const g = this._ghostAppearance(i, ghostMode);
          ctx.fillStyle = isTargetGhost ? mixWithWhite(col, 0.68) : g.fill;
          ctx.fill(this.partPaths[i]);
          if (this.visual.stroke === "self" && ghostMode !== "vellum") {
            ctx.strokeStyle = ctx.fillStyle;
            ctx.lineWidth = seam.width;
            ctx.stroke(this.partPaths[i]);
          } else {
            ctx.save();
            ctx.globalAlpha = g.strokeAlpha;
            ctx.strokeStyle = g.stroke;
            ctx.lineWidth = ghostLineW;
            ctx.stroke(this.partPaths[i]);
            ctx.restore();
          }
          continue;
        }

        if (this.colorByComponent && spotlight === i && this.geom.closed_comp) {
          const polys = this.renderedParts[i];
          const groups = new Map();
          for (let pi = 0; pi < polys.length; pi++) {
            const cid = this.geom.closed_comp[pi] || 0;
            const fill = COMP_PALETTE[cid % COMP_PALETTE.length];
            if (!groups.has(fill)) groups.set(fill, new Path2D());
            const gp = groups.get(fill);
            const pts = polys[pi];
            for (let j = 0; j < pts.length; j++) {
              if (j === 0) gp.moveTo(pts[j][0], pts[j][1]);
              else gp.lineTo(pts[j][0], pts[j][1]);
            }
            gp.closePath();
          }
          for (const [fill, gp] of groups) {
            ctx.fillStyle = fill;
            ctx.fill(gp);
            this._strokePartPath(ctx, gp, fill, seam);
          }
        } else {
          ctx.fillStyle = col;
          ctx.fill(this.partPaths[i]);
          this._strokePartPath(ctx, this.partPaths[i], col, seam);
        }
      }
    }

    ctx.restore();
    this._drawOuterBorder(ctx, scale);
    ctx.restore();
  }

  _ensureGhostLayer(cssW, cssH, dpr, pw, ph) {
    const ghostMode = this.getGhostMode();
    const gKey = `${this.geom.id}|${this.paletteKey}|${ghostMode}|${cssW}|${cssH}|${dpr}|${this.zoom.toFixed(4)}|${this.panX.toFixed(1)}|${this.panY.toFixed(1)}`;
    const gc = this._ensureOffscreen("_ghostCanvas", pw, ph);
    if (this._ghostKey === gKey) return gc;
    this._ghostKey = gKey;

    const { scale, cx, cy } = this._getViewTransform(cssW, cssH);
    const gctx = gc.getContext("2d");
    gctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    gctx.fillStyle = BG_COLOR;
    gctx.fillRect(0, 0, cssW, cssH);
    gctx.translate(cx, cy);
    gctx.scale(scale, -scale);

    const k = this.geom.motions.length;
    const isSelf = this.visual.stroke === "self";
    const seamW = (ghostMode === "vellum" ? 0.55 : Math.min(0.92, this.visual.strokePx ?? 0.9)) / scale;
    gctx.save();
    gctx.clip(this.outerPath);
    gctx.lineJoin = "round";
    for (let i = 0; i < k; i++) {
      const g = this._ghostAppearance(i, ghostMode);
      gctx.fillStyle = g.fill;
      gctx.fill(this.partPaths[i]);
      if (isSelf && ghostMode !== "vellum") {
        gctx.strokeStyle = g.fill;
        gctx.lineWidth = 0.35 / scale;
        gctx.stroke(this.partPaths[i]);
      } else {
        gctx.save();
        gctx.globalAlpha = g.strokeAlpha;
        gctx.strokeStyle = g.stroke;
        gctx.lineWidth = seamW;
        gctx.stroke(this.partPaths[i]);
        gctx.restore();
      }
    }
    gctx.restore();
    this._drawOuterBorder(gctx, scale);
    return gc;
  }

  _buildTransformedPath(partIdx, iso, e) {
    const polys = this.renderedParts[partIdx];
    const p2d = new Path2D();
    for (let pi = 0; pi < polys.length; pi++) {
      const pts = polys[pi];
      for (let j = 0; j < pts.length; j++) {
        const w = applyRelIsoPoint(pts[j], iso, e);
        if (j === 0) p2d.moveTo(w[0], w[1]);
        else p2d.lineTo(w[0], w[1]);
      }
      p2d.closePath();
    }
    return p2d;
  }

  _drawGeometricCues(ctx, state, scale, movingList) {
    // 1. Subtle dashed mirror axes (#365670, clipped to outer polygon)
    if (state.axes.length > 0) {
      ctx.save();
      ctx.clip(this.outerPath);
      ctx.strokeStyle = "#365670";
      ctx.lineWidth = 1.4 / scale;
      ctx.lineCap = "round";
      ctx.setLineDash([6 / scale, 5 / scale]);
      for (const ax of state.axes) {
        ctx.globalAlpha = 0.54 * ax.alpha;
        const L = 1.45;
        ctx.beginPath();
        ctx.moveTo(ax.ax - ax.ux * L, ax.ay - ax.uy * L);
        ctx.lineTo(ax.ax + ax.ux * L, ax.ay + ax.uy * L);
        ctx.stroke();
      }
      ctx.restore();
    }

    // 2. Directional glide-reflection slide vector along the mirror axis
    if (state.glideArrows && state.glideArrows.length > 0) {
      ctx.save();
      ctx.clip(this.outerPath);
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      for (const ga of state.glideArrows) {
        const len = ga.slide * ga.e;
        if (Math.abs(len) < 1e-3) continue;
        // Anchor arrow at the orthogonal projection of the moving source centroid onto the glide axis
        // so consecutive glides (0->1, 1->2) trace end-to-end segments along the axis!
        const srcC = ga.fromCenter || [ga.ax, ga.ay];
        const proj = (srcC[0] - ga.ax) * ga.ux + (srcC[1] - ga.ay) * ga.uy;
        const x0 = ga.ax + proj * ga.ux;
        const y0 = ga.ay + proj * ga.uy;
        const x1 = x0 + len * ga.ux;
        const y1 = y0 + len * ga.uy;
        const dir = ga.slide >= 0 ? 1 : -1;
        const head = Math.min(Math.abs(len) * 0.42, 10 / scale);
        const hux = ga.ux * dir, huy = ga.uy * dir;
        const hnx = -huy, hny = hux;

        // Crisp white halo behind shaft AND arrowhead
        ctx.globalAlpha = 0.84 * ga.alpha;
        ctx.strokeStyle = "#FFFFFF";
        ctx.lineWidth = 4.4 / scale;
        ctx.beginPath();
        ctx.moveTo(x0, y0);
        ctx.lineTo(x1, y1);
        ctx.moveTo(x1 - head * hux + 0.55 * head * hnx, y1 - head * huy + 0.55 * head * hny);
        ctx.lineTo(x1, y1);
        ctx.lineTo(x1 - head * hux - 0.55 * head * hnx, y1 - head * huy - 0.55 * head * hny);
        ctx.stroke();

        // Deep slate vector + arrowhead
        ctx.globalAlpha = 0.94 * ga.alpha;
        ctx.strokeStyle = "#234B62";
        ctx.lineWidth = 1.9 / scale;
        ctx.beginPath();
        ctx.moveTo(x0, y0);
        ctx.lineTo(x1, y1);
        ctx.moveTo(x1 - head * hux + 0.55 * head * hnx, y1 - head * huy + 0.55 * head * hny);
        ctx.lineTo(x1, y1);
        ctx.lineTo(x1 - head * hux - 0.55 * head * hnx, y1 - head * huy - 0.55 * head * hny);
        ctx.stroke();
      }
      ctx.restore();
    }

    // 3. Sweeping circular arcs & dashed spokes from rotation centers (dodecagon-motion.svg style!)
    if (movingList.length <= 4) {
      for (const mv of movingList) {
        if (mv.iso.type !== "rot" || mv.iso.centerDist > 1.25) continue;
        if (!mv.showSpoke && !mv.showArc) continue;
        const anchor = this.partAnchors[mv.from] || this.partCenters[mv.from];
        const dx0 = anchor[0] - mv.iso.cx;
        const dy0 = anchor[1] - mv.iso.cy;
        const rArm = Math.hypot(dx0, dy0);
        if (rArm < 0.04) continue;

        const a0 = Math.atan2(dy0, dx0);
        const sweepRad = (mv.iso.deg * mv.e * Math.PI) / 180;
        const a1 = a0 + sweepRad;
        const curX = mv.iso.cx + rArm * Math.cos(a1);
        const curY = mv.iso.cy + rArm * Math.sin(a1);
        const alpha = Math.min(1, Math.sin(Math.PI * mv.e) * 2.4 + 0.15);

        // Sweeping arc (traced live as the copy turns around an off-center pivot)
        if (mv.showArc && Math.abs(sweepRad) > 0.03) {
          const arcR = Math.min(rArm * 0.72, 0.34);
          const anticlockwise = sweepRad < 0;
          ctx.save();
          ctx.lineCap = "round";
          ctx.strokeStyle = "#FFFFFF";
          ctx.globalAlpha = 0.62 * alpha;
          ctx.lineWidth = 3.2 / scale;
          ctx.beginPath();
          ctx.arc(mv.iso.cx, mv.iso.cy, arcR, a0, a1, anticlockwise);
          ctx.stroke();

          ctx.strokeStyle = "#2A485D";
          ctx.globalAlpha = 0.68 * alpha;
          ctx.lineWidth = 1.25 / scale;
          ctx.beginPath();
          ctx.arc(mv.iso.cx, mv.iso.cy, arcR, a0, a1, anticlockwise);
          ctx.stroke();
          ctx.restore();
        }

        // Dashed spoke from center to rotating anchor
        if (mv.showSpoke) {
          const spokeLen = mv.showArc ? Math.min(rArm * 0.72, 0.34) : Math.min(rArm, 0.62);
          const sx = mv.iso.cx + spokeLen * Math.cos(a1);
          const sy = mv.iso.cy + spokeLen * Math.sin(a1);
          ctx.save();
          ctx.lineCap = "round";
          ctx.setLineDash([5 / scale, 4 / scale]);
          ctx.strokeStyle = "#FFFFFF";
          ctx.globalAlpha = 0.68 * alpha;
          ctx.lineWidth = 2.8 / scale;
          ctx.beginPath();
          ctx.moveTo(mv.iso.cx, mv.iso.cy);
          ctx.lineTo(sx, sy);
          ctx.stroke();

          ctx.strokeStyle = "#234B62";
          ctx.globalAlpha = 0.78 * alpha;
          ctx.lineWidth = 1.3 / scale;
          ctx.stroke();
          ctx.restore();
        }
      }
    }

    // 4. Crisp rotation center dots (#234B62 with white halo)
    if (state.centers.length > 0) {
      const rDot = (this.compact ? 4.1 : 5.0) / scale;
      const haloW = 2.1 / scale;
      ctx.save();
      for (const pt of state.centers) {
        ctx.globalAlpha = 0.94 * pt.alpha;
        ctx.beginPath();
        ctx.arc(pt.cx, pt.cy, rDot, 0, Math.PI * 2);
        ctx.fillStyle = "#234B62";
        ctx.fill();
        ctx.strokeStyle = "#FFFFFF";
        ctx.lineWidth = haloW;
        ctx.stroke();
      }
      ctx.restore();
    }
  }

  _notifyStage(stage) {
    const key = stage ? `${stage.index}|${stage.count}|${stage.label_en}` : "";
    if (key !== this._lastStageKey) {
      this._lastStageKey = key;
      this.onStageChange(stage);
    }
  }

  _renderChoreographyFrame(ctx, cssW, cssH, dpr, pw, ph) {
    const chState = evalChoreography(this.choreography, this.animProgress);
    this._notifyStage(chState.stage);

    const k = this.geom.motions.length;
    const protoCount = this.geom.prototype.length;
    const ghostMode = this.getGhostMode();

    if (chState.isFull) {
      const sc = this._ensureOffscreen("_staticCanvas", pw, ph);
      const sKey = `${this.geom.id}|${this.paletteKey}|full|${cssW}|${cssH}|${dpr}|${this.zoom.toFixed(4)}|${this.panX.toFixed(1)}|${this.panY.toFixed(1)}`;
      if (this._staticKey !== sKey) {
        this._staticKey = sKey;
        this._renderStaticLayer(sc.getContext("2d"), cssW, cssH, dpr);
      }
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.drawImage(sc, 0, 0);
      return;
    }

    const { scale, cx, cy } = this._getViewTransform(cssW, cssH);
    const seam = this._seamSpec(scale);

    // 1. Background layer: soft ghost or smooth fade from full -> ghost
    if (chState.ghostMix >= 0.999) {
      const gc = this._ensureGhostLayer(cssW, cssH, dpr, pw, ph);
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.drawImage(gc, 0, 0);
    } else {
      ctx.save();
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.fillStyle = BG_COLOR;
      ctx.fillRect(0, 0, cssW, cssH);
      ctx.translate(cx, cy);
      ctx.scale(scale, -scale);
      ctx.save();
      ctx.clip(this.outerPath);
      ctx.lineJoin = "round";
      const targetRgb = ghostMode === "vellum" ? [242, 239, 231] : [253, 252, 248];
      const maxW = ghostMode === "vellum" ? 0.98 : 0.87;
      const wMix = maxW * chState.ghostMix;
      const ghostLineW = (ghostMode === "vellum" ? 0.55 : Math.min(0.92, this.visual.strokePx ?? 0.9)) / scale;
      for (let i = 0; i < k; i++) {
        const col = this.partColors[i] || "#1B9488";
        const isSeed = chState.revealed.has(i);
        const fill = isSeed ? col : mixWithWhite(col, wMix, targetRgb);
        ctx.fillStyle = fill;
        ctx.fill(this.partPaths[i]);
        if (!isSeed && ghostMode === "vellum" && chState.ghostMix > 0.35) {
          ctx.save();
          ctx.globalAlpha = 0.6 * ((chState.ghostMix - 0.35) / 0.65);
          ctx.strokeStyle = VELLUM_LINE;
          ctx.lineWidth = ghostLineW;
          ctx.stroke(this.partPaths[i]);
          ctx.restore();
        } else {
          this._strokePartPath(ctx, this.partPaths[i], fill, seam);
        }
      }
      ctx.restore();
      this._drawOuterBorder(ctx, scale);
      ctx.restore();
      return;
    }

    // 2. Draw all currently revealed parts vividly (with gentle source softening on active parents)
    ctx.save();
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.translate(cx, cy);
    ctx.scale(scale, -scale);
    ctx.lineJoin = "round";
    ctx.lineCap = "round";

    ctx.save();
    ctx.clip(this.outerPath);
    for (const idx of chState.revealed) {
      const baseCol = this.partColors[idx] || "#1B9488";
      const dimW = chState.dimmedSources.get(idx) || 0;
      const col = dimW > 1e-3 ? mixWithWhite(baseCol, dimW) : baseCol;
      ctx.fillStyle = col;
      ctx.fill(this.partPaths[idx]);
      this._strokePartPath(ctx, this.partPaths[idx], col, seam);
    }
    ctx.restore();

    // 3. Draw active moving copies with exact Euclidean transformations & clean color transitions
    const useAffineFast = protoCount > 36 || chState.moving.length > 20;
    for (let mi = 0; mi < chState.moving.length; mi++) {
      const mv = chState.moving[mi];
      const colFrom = this.partColors[mv.from] || "#1B9488";
      const colTo = this.partColors[mv.to] || colFrom;
      const isFlip = mv.iso.type === "refl" || mv.iso.type === "glide";
      // For 3D reflections/glides, keep front face vivid until edge-on (0.43..0.57)
      // so the back face emerges cleanly with zero muddy mid-hue wash!
      const colU = isFlip ? ease5((mv.e - 0.43) / 0.14) : mv.colorU;
      const col = mixOklabHex(colFrom, colTo, colU);
      const absCp = isFlip ? Math.abs(Math.cos(Math.PI * mv.e)) : 1;
      const liftPulse = Math.sin(Math.PI * mv.e);

      ctx.save();
      if (useAffineFast) {
        const [a, b, c, d, tx, ty] = relIsoAffine2D(mv.iso, mv.e);
        ctx.transform(a, b, c, d, tx, ty);
        ctx.fillStyle = col;
        ctx.fill(this.partPaths[mv.from]);
        if (seam.mode === "self") {
          ctx.strokeStyle = col;
          ctx.lineWidth = seam.width;
          ctx.stroke(this.partPaths[mv.from]);
        } else {
          ctx.strokeStyle = absCp > 0.14 ? seam.stroke : col;
          ctx.lineWidth = seam.width * (absCp > 0.14 ? 1 + 0.25 * liftPulse : 1.3);
          ctx.stroke(this.partPaths[mv.from]);
        }
      } else {
        const movedPath = this._buildTransformedPath(mv.from, mv.iso, mv.e);
        ctx.fillStyle = col;
        ctx.fill(movedPath);
        if (seam.mode === "self") {
          ctx.strokeStyle = col;
          ctx.lineWidth = seam.width;
          ctx.stroke(movedPath);
        } else if (isFlip && absCp < 0.22) {
          ctx.strokeStyle = col;
          ctx.lineWidth = (1.35 * (1 - absCp)) / scale;
          ctx.stroke(movedPath);
        } else {
          ctx.strokeStyle = seam.stroke;
          const mult = isFlip ? Math.max(0.4, absCp) * (1 + 0.2 * liftPulse) : 1 + 0.35 * liftPulse;
          ctx.lineWidth = seam.width * mult;
          ctx.stroke(movedPath);
        }
      }
      ctx.restore();
    }

    // 4. Crisp outer frame + geometric cues on top
    this._drawOuterBorder(ctx, scale);
    if (chState.glideArrows && chState.glideArrows.length > 0) {
      for (const ga of chState.glideArrows) {
        if (ga.fromIdx !== undefined) ga.fromCenter = this.partCenters[ga.fromIdx];
      }
    }
    this._drawGeometricCues(ctx, chState, scale, chState.moving);
    ctx.restore();
  }

  render() {
    const ctx = this.ctx;
    const rect = this.canvas.getBoundingClientRect();
    const cssW = Math.max(200, Math.round(rect.width || 560));
    const cssH = Math.max(200, Math.round(rect.height || 520));
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    const pw = Math.round(cssW * dpr);
    const ph = Math.round(cssH * dpr);

    if (this.canvas.width !== pw || this.canvas.height !== ph) {
      this.canvas.width = pw;
      this.canvas.height = ph;
    }

    if (!this.geom) {
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.fillStyle = BG_COLOR;
      ctx.fillRect(0, 0, cssW, cssH);
      return;
    }

    if (this.animMode === "ensemble" && this.animActive && this.choreography) {
      this._renderChoreographyFrame(ctx, cssW, cssH, dpr, pw, ph);
      return;
    }

    const ghostMode = this.getGhostMode();
    const staticKey = `${this.geom.id}|${this.paletteKey}|${ghostMode}|${cssW}|${cssH}|${dpr}|${this.zoom.toFixed(4)}|${this.panX.toFixed(1)}|${this.panY.toFixed(1)}|${this.selectedPart}|${this.colorByComponent ? 1 : 0}|${this.animActive && this.animMode === "pair" ? `${this.animSrc}:${this.animDst}` : "s"}`;
    const sc = this._ensureOffscreen("_staticCanvas", pw, ph);
    if (this._staticKey !== staticKey) {
      this._staticKey = staticKey;
      this._renderStaticLayer(sc.getContext("2d"), cssW, cssH, dpr);
    }

    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.drawImage(sc, 0, 0);

    if (this.animActive && this.animMode === "pair") {
      const mSrc = this.geom.motions[this.animSrc];
      const mDst = this.geom.motions[this.animDst];
      const iso = computeRelIsometry(mSrc, mDst);
      const e = ease5(this.animProgress);
      const { scale, cx, cy } = this._getViewTransform(cssW, cssH);
      const seam = this._seamSpec(scale);
      const isFlip = iso.type === "refl" || iso.type === "glide";
      const colU = isFlip ? ease5((e - 0.43) / 0.14) : e;
      const col = mixOklabHex(this.partColors[this.animSrc] || "#1B9488", this.partColors[this.animDst] || "#1B9488", colU);
      const useAffineFast = this.geom.prototype.length > 36;

      ctx.save();
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.translate(cx, cy);
      ctx.scale(scale, -scale);
      ctx.lineJoin = "round";
      if (useAffineFast) {
        const [a, b, c, d, tx, ty] = relIsoAffine2D(iso, e);
        ctx.transform(a, b, c, d, tx, ty);
        ctx.fillStyle = col;
        ctx.fill(this.partPaths[this.animSrc]);
        this._strokePartPath(ctx, this.partPaths[this.animSrc], col, seam);
      } else {
        const movedPath = this._buildTransformedPath(this.animSrc, iso, e);
        ctx.fillStyle = col;
        ctx.fill(movedPath);
        this._strokePartPath(ctx, movedPath, col, seam);
      }
      ctx.restore();

      ctx.save();
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.translate(cx, cy);
      ctx.scale(scale, -scale);
      const cueState = {
        centers: iso.type === "rot" && iso.centerDist <= 1.35 ? [{ cx: iso.cx, cy: iso.cy, alpha: 0.95 }] : [],
        axes: (iso.type === "refl" || iso.type === "glide") && iso.axisDist <= 1.0 ? [{ ax: iso.ax, ay: iso.ay, ux: iso.ux, uy: iso.uy, alpha: 0.95 }] : [],
        glideArrows: iso.type === "glide" && iso.axisDist <= 1.0 ? [{ ax: iso.ax, ay: iso.ay, ux: iso.ux, uy: iso.uy, slide: iso.slide, e, alpha: 0.95, fromCenter: this.partCenters[this.animSrc] }] : [],
      };
      this._drawGeometricCues(ctx, cueState, scale, [{
        from: this.animSrc,
        to: this.animDst,
        iso,
        e,
        showSpoke: iso.type === "rot",
        showArc: iso.type === "rot" && iso.centerDist > 0.04,
      }]);
      ctx.restore();
    }
  }

  exportSVG() {
    if (!this.geom) return "";
    const S = 1000;
    const pad = 0.88;
    const scale = S * 0.5 * pad;
    const toSvg = ([x, y]) => `${(S * 0.5 + x * scale).toFixed(2)},${(S * 0.5 - y * scale).toFixed(2)}`;
    const k = this.geom.motions.length;
    const v = this.visual;
    const swBase = (v.strokePx ?? 1.0) * 1.15;
    const lines = [
      `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${S} ${S}" width="${S}" height="${S}">`,
      `  <rect width="${S}" height="${S}" fill="${BG_COLOR}"/>`,
    ];
    for (let i = 0; i < k; i++) {
      const col = this.partColors[i] || "#1B9488";
      const d = this.renderedParts[i]
        .map((poly) => `M${poly.map(toSvg).join("L")}Z`)
        .join("");
      const st = v.stroke === "ink" ? "#172C42" : v.stroke === "soft-ink" ? "rgba(23,44,66,0.28)" : v.stroke === "self" ? col : "#FFFFFF";
      lines.push(`  <path d="${d}" fill="${col}" stroke="${st}" stroke-width="${swBase.toFixed(2)}" stroke-linejoin="round"/>`);
    }
    const outerD = `M${this.geom.outer.map(toSvg).join("L")}Z`;
    lines.push(`  <path d="${outerD}" fill="none" stroke="#172C42" stroke-width="2.4" stroke-linejoin="round"/>`);
    lines.push(`</svg>`);
    return lines.join("\n");
  }
}
