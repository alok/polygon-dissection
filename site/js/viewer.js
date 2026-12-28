/**
 * High-DPI interactive vector dissection stage.
 *
 * Driven by exact Euclidean symmetry-generator choreographies (choreography.js):
 *  - Rock-steady outer regular n-gon frame (no camera bounces, no radial explosions).
 *  - Soft white-mixed pastel ghost for unrevealed parts, crisp white seams, and
 *    OKLab color transitions as each copy moves by its true rotation, 3D reflection,
 *    glide reflection, or translation and locks into place.
 *  - Minimal geometric cues matching dodecagon-motion.svg & octagon-motion.svg:
 *    marked rotation centers (#234b62 with white halo) and dashed mirror axes (#365670).
 *  - Optional single-part pair inspector ("pair" mode) + click-to-spotlight components.
 *  - Cached ghost/part Path2D and offscreen sprites for locked 60fps across all sizes.
 */

import { computeSmartColors, mixWithWhite, mixOklabHex } from "./palette.js";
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

const clamp = (v, lo = 0, hi = 1) => Math.max(lo, Math.min(hi, v));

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
    this.compact = Boolean(opts.compact);

    this.geom = null;
    this.renderedParts = [];
    this.partPaths = [];       // prebuilt Path2D in world coords per part
    this.partBBoxes = [];
    this.partCenters = [];
    this.partColors = [];
    this.ghostColors = [];
    this.outerPath = null;
    this.choreography = null;

    this.selectedPart = null;
    this.colorByComponent = false;
    this.showOutline = true;

    // Animation state: "ensemble" (mathematical generator choreography) or "pair" (single pair)
    this.animMode = "ensemble";
    this.animSrc = 0;
    this.animDst = 1;
    this.animProgress = 0;
    this.animPlaying = false;
    this.animLoopAll = true;
    this.animActive = false;
    this._raf = null;
    this._lastTs = 0;

    // Offscreen caches
    this._staticCanvas = null;
    this._staticKey = "";
    this._ghostCanvas = null;
    this._ghostKey = "";
    this._movingCanvas = null;
    this._movingKey = "";
    this._partSprites = null; // Map<partIdx, canvas> for dense prototypes (> 45 polys)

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
    this.selectedPart = null;
    this.zoom = 1;
    this.panX = 0;
    this.panY = 0;
    this.animSrc = 0;
    this.animDst = geom && geom.motions.length > 1 ? 1 : 0;
    this.animActive = false;
    this.animProgress = 0;
    this._staticKey = "";
    this._ghostKey = "";
    this._movingKey = "";
    this._partSprites = null;
    this._precomputeParts();
    this.render();
  }

  _precomputeParts() {
    this.renderedParts = [];
    this.partPaths = [];
    this.partBBoxes = [];
    this.partCenters = [];
    this.partColors = [];
    this.ghostColors = [];
    this.outerPath = null;
    this.choreography = null;
    if (!this.geom) return;

    const k = this.geom.motions.length;
    for (let i = 0; i < k; i++) {
      const m = this.geom.motions[i];
      let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
      let areaSum = 0, cx = 0, cy = 0;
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
        if (pa > 1e-12) { cx += pcx * pa; cy += pcy * pa; areaSum += pa; }
        return wPoly;
      });
      if (areaSum > 1e-12) { cx /= areaSum; cy /= areaSum; }
      else { cx = 0.5 * (minX + maxX); cy = 0.5 * (minY + maxY); }
      this.renderedParts.push(polys);
      this.partPaths.push(p2d);
      this.partBBoxes.push([minX, maxX, minY, maxY]);
      this.partCenters.push([cx, cy]);
    }

    const oPath = new Path2D();
    const out = this.geom.outer;
    for (let j = 0; j < out.length; j++) {
      if (j === 0) oPath.moveTo(out[j][0], out[j][1]);
      else oPath.lineTo(out[j][0], out[j][1]);
    }
    oPath.closePath();
    this.outerPath = oPath;

    this.partColors = computeSmartColors(this.geom, this.renderedParts);
    this.ghostColors = this.partColors.map((hex) => mixWithWhite(hex, 0.84));
    this.choreography = buildChoreography(this.geom, this.partCenters);
  }

  setAnimMode(mode) {
    this.animMode = mode === "pair" ? "pair" : "ensemble";
    this.stopAnimation();
    this.animProgress = 0;
    this.animActive = false;
    if (this.animMode === "ensemble") this.selectedPart = null;
    this.render();
  }

  selectPart(partIdx) {
    if (!this.geom) return;
    if (partIdx === null || partIdx < 0 || partIdx >= this.geom.motions.length) {
      this.selectedPart = null;
    } else {
      this.selectedPart = partIdx;
    }
    this.animActive = false;
    this.animProgress = 0;
    this.stopAnimation();
    this.render();
    this.onSelectPart(this.selectedPart);
  }

  setColorByComponent(enabled) {
    this.colorByComponent = Boolean(enabled);
    this._staticKey = "";
    this._movingKey = "";
    this.render();
  }

  setMotionPair(src, dst) {
    if (!this.geom) return;
    const k = this.geom.motions.length;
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
    this.animMode = "ensemble";
    this.selectedPart = null;
    this.animProgress = clamp(u);
    this.animActive = this.animProgress > 1e-4 && this.animProgress < 1 - 1e-4;
    this.render();
    this.onAnimProgress(this.animProgress, this.animSrc, this.animDst);
  }

  setAnimProgress(u) {
    if (this.animMode === "ensemble") {
      this.setEnsembleProgress(u);
      return;
    }
    this.animProgress = clamp(u);
    this.animActive = true;
    this.render();
    this.onAnimProgress(this.animProgress, this.animSrc, this.animDst);
  }

  playEnsemble(loop = true) {
    if (!this.geom || this.geom.motions.length < 2 || !this.choreography) return;
    this.stopAnimation();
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
          this.animProgress = 0;
          this.animActive = false;
          this.animPlaying = false;
        }
      }
      this.animActive = this.animProgress > 1e-4 && this.animProgress < 1 - 1e-4;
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
    this.animSrc = src;
    this.animDst = dst;
    this.animLoopAll = loopAll;
    this.selectedPart = src;
    this.animActive = true;
    this.animProgress = 0;
    this.animPlaying = true;
    this._lastTs = performance.now();
    const tick = (ts) => {
      if (!this.animPlaying) return;
      const dt = Math.min(0.05, (ts - this._lastTs) / 1000);
      this._lastTs = ts;
      this.animProgress += dt * 0.56;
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
    this.selectedPart = null;
    this.animActive = false;
    this.animProgress = 0;
    this.stopAnimation();
    this.render();
    this.onSelectPart(null);
  }

  _getViewTransform(w, h) {
    const pad = this.compact ? 0.88 : 0.84;
    const scale = Math.min(w, h) * 0.5 * pad * this.zoom;
    return { scale, cx: w * 0.5 + this.panX, cy: h * 0.5 + this.panY };
  }

  _worldToScreen(wx, wy, w, h) {
    const { scale, cx, cy } = this._getViewTransform(w, h);
    return [cx + wx * scale, cy - wy * scale];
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

  _seamStyle(scale, dense, veryDense, inkPrint, k) {
    if (inkPrint && !dense) return { stroke: "#1E2D3D", width: 0.9 / scale };
    if (dense) return { stroke: null, width: (veryDense ? 0.25 : 0.4) / scale };
    const px = k >= 180 ? 0.35 : k >= 60 ? 0.52 : 0.95;
    return { stroke: "#FFFFFF", width: px / scale };
  }

  _drawOuterBorder(ctx, scale) {
    ctx.save();
    ctx.strokeStyle = "#1D2D42";
    ctx.lineWidth = (this.compact ? 1.75 : 2.15) / scale;
    ctx.lineJoin = "round";
    ctx.stroke(this.outerPath);
    ctx.restore();
  }

  _renderStaticLayer(ctx, cssW, cssH, dpr) {
    const { scale, cx, cy } = this._getViewTransform(cssW, cssH);
    ctx.save();
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.fillStyle = "#FCFBF7";
    ctx.fillRect(0, 0, cssW, cssH);

    ctx.translate(cx, cy);
    ctx.scale(scale, -scale);

    const k = this.geom.motions.length;
    const protoCount = this.geom.prototype.length;
    const dense = protoCount > 60;
    const veryDense = protoCount > 250;
    const inkPrint = this.geom.id === "triangle-5-patrakeev" || this.geom.strokeStyle === "ink";
    const isPairAnim = this.animActive && this.animMode === "pair";
    const spotlight = isPairAnim ? this.animSrc : this.selectedPart;
    const seam = this._seamStyle(scale, dense, veryDense, inkPrint, k);

    ctx.save();
    ctx.clip(this.outerPath);
    ctx.lineJoin = "round";
    ctx.lineCap = "round";

    for (let i = 0; i < k; i++) {
      const isFocused = spotlight === null || spotlight === i;
      const isTargetGhost = isPairAnim && i === this.animDst && this.animSrc !== this.animDst;
      const col = this.partColors[i] || "#1B9488";
      const ghost = this.ghostColors[i] || "#EAECEF";

      if (isPairAnim && i === this.animSrc) {
        ctx.fillStyle = ghost;
        ctx.fill(this.partPaths[i]);
        ctx.strokeStyle = "#FFFFFF";
        ctx.lineWidth = seam.width;
        ctx.stroke(this.partPaths[i]);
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
          ctx.strokeStyle = dense ? fill : (seam.stroke || "#FFFFFF");
          ctx.lineWidth = seam.width;
          ctx.stroke(gp);
        }
      } else {
        const fill = isFocused ? col : (isTargetGhost ? mixWithWhite(col, 0.72) : ghost);
        ctx.fillStyle = fill;
        ctx.fill(this.partPaths[i]);
        ctx.strokeStyle = dense ? fill : (isFocused ? (seam.stroke || "#FFFFFF") : "#FFFFFF");
        ctx.lineWidth = seam.width;
        ctx.stroke(this.partPaths[i]);
      }
    }
    ctx.restore();

    this._drawOuterBorder(ctx, scale);
    ctx.restore();
  }

  _ensureGhostLayer(cssW, cssH, dpr, pw, ph) {
    const gKey = `${this.geom.id}|${cssW}|${cssH}|${dpr}|${this.zoom.toFixed(4)}|${this.panX.toFixed(1)}|${this.panY.toFixed(1)}`;
    const gc = this._ensureOffscreen("_ghostCanvas", pw, ph);
    if (this._ghostKey === gKey) return gc;
    this._ghostKey = gKey;

    const { scale, cx, cy } = this._getViewTransform(cssW, cssH);
    const gctx = gc.getContext("2d");
    gctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    gctx.fillStyle = "#FCFBF7";
    gctx.fillRect(0, 0, cssW, cssH);
    gctx.translate(cx, cy);
    gctx.scale(scale, -scale);

    const k = this.geom.motions.length;
    const dense = this.geom.prototype.length > 60;
    const seamW = (k >= 180 ? 0.35 : k >= 60 ? 0.5 : 0.85) / scale;
    gctx.save();
    gctx.clip(this.outerPath);
    gctx.lineJoin = "round";
    for (let i = 0; i < k; i++) {
      const ghost = this.ghostColors[i] || "#ECEFF2";
      gctx.fillStyle = ghost;
      gctx.fill(this.partPaths[i]);
      gctx.strokeStyle = dense ? ghost : "#FFFFFF";
      gctx.lineWidth = seamW;
      gctx.stroke(this.partPaths[i]);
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
      ctx.lineWidth = 1.35 / scale;
      ctx.lineCap = "round";
      ctx.setLineDash([6 / scale, 5 / scale]);
      for (const ax of state.axes) {
        ctx.globalAlpha = 0.58 * ax.alpha;
        const L = 1.4;
        ctx.beginPath();
        ctx.moveTo(ax.ax - ax.ux * L, ax.ay - ax.uy * L);
        ctx.lineTo(ax.ax + ax.ux * L, ax.ay + ax.uy * L);
        ctx.stroke();
      }
      ctx.restore();
    }

    // 2. Subtle dashed spoke from rotation center to moving piece (only for <= 3 simultaneous rotations)
    if (movingList.length <= 3) {
      for (const mv of movingList) {
        if (!mv.showSpoke || mv.iso.type !== "rot" || mv.iso.centerDist > 1.25) continue;
        const cPos = applyRelIsoPoint(this.partCenters[mv.from], mv.iso, mv.e);
        const alpha = Math.min(1, Math.sin(Math.PI * mv.e) * 2.5);
        ctx.save();
        ctx.lineCap = "round";
        ctx.setLineDash([5 / scale, 4 / scale]);
        ctx.strokeStyle = "#FFFFFF";
        ctx.globalAlpha = 0.65 * alpha;
        ctx.lineWidth = 2.6 / scale;
        ctx.beginPath();
        ctx.moveTo(mv.iso.cx, mv.iso.cy);
        ctx.lineTo(cPos[0], cPos[1]);
        ctx.stroke();
        ctx.strokeStyle = "#234B62";
        ctx.globalAlpha = 0.72 * alpha;
        ctx.lineWidth = 1.25 / scale;
        ctx.stroke();
        ctx.restore();
      }
    }

    // 3. Crisp rotation center dots (#234b62 with white halo, matching dodecagon-motion.svg)
    if (state.centers.length > 0) {
      const rDot = (this.compact ? 4.2 : 5.0) / scale;
      const haloW = 2.0 / scale;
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

  /**
   * Render one frame of the mathematical symmetry-generator choreography.
   */
  _renderChoreographyFrame(ctx, cssW, cssH, dpr, pw, ph) {
    const chState = evalChoreography(this.choreography, this.animProgress);
    const k = this.geom.motions.length;
    const protoCount = this.geom.prototype.length;
    const dense = protoCount > 60;
    const veryDense = protoCount > 250;
    const inkPrint = this.geom.id === "triangle-5-patrakeev" || this.geom.strokeStyle === "ink";

    // Full assembled rest frame -> blit static cache directly!
    if (chState.isFull) {
      const sc = this._ensureOffscreen("_staticCanvas", pw, ph);
      const sKey = `${this.geom.id}|full|${cssW}|${cssH}|${dpr}|${this.zoom.toFixed(4)}|${this.panX.toFixed(1)}|${this.panY.toFixed(1)}`;
      if (this._staticKey !== sKey) {
        this._staticKey = sKey;
        this._renderStaticLayer(sc.getContext("2d"), cssW, cssH, dpr);
      }
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.drawImage(sc, 0, 0);
      return;
    }

    const { scale, cx, cy } = this._getViewTransform(cssW, cssH);
    const seam = this._seamStyle(scale, dense, veryDense, inkPrint, k);

    // 1. Background layer: soft pastel ghost (or smooth cross-fade from full -> ghost)
    if (chState.ghostMix >= 0.999) {
      const gc = this._ensureGhostLayer(cssW, cssH, dpr, pw, ph);
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.drawImage(gc, 0, 0);
    } else {
      ctx.save();
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.fillStyle = "#FCFBF7";
      ctx.fillRect(0, 0, cssW, cssH);
      ctx.translate(cx, cy);
      ctx.scale(scale, -scale);
      ctx.save();
      ctx.clip(this.outerPath);
      ctx.lineJoin = "round";
      const wMix = 0.84 * chState.ghostMix;
      for (let i = 0; i < k; i++) {
        const col = this.partColors[i] || "#1B9488";
        const fill = chState.revealed.has(i) ? col : mixWithWhite(col, wMix);
        ctx.fillStyle = fill;
        ctx.fill(this.partPaths[i]);
        ctx.strokeStyle = dense ? fill : (seam.stroke || "#FFFFFF");
        ctx.lineWidth = seam.width;
        ctx.stroke(this.partPaths[i]);
      }
      ctx.restore();
      this._drawOuterBorder(ctx, scale);
      ctx.restore();
      return;
    }

    // 2. Draw all currently locked-in (revealed) parts vividly on top of the ghost
    ctx.save();
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.translate(cx, cy);
    ctx.scale(scale, -scale);
    ctx.lineJoin = "round";
    ctx.lineCap = "round";

    ctx.save();
    ctx.clip(this.outerPath);
    for (const idx of chState.revealed) {
      const col = this.partColors[idx] || "#1B9488";
      ctx.fillStyle = col;
      ctx.fill(this.partPaths[idx]);
      ctx.strokeStyle = dense ? col : (seam.stroke || "#FFFFFF");
      ctx.lineWidth = seam.width;
      ctx.stroke(this.partPaths[idx]);
    }
    ctx.restore();

    // 3. Draw active moving copies with exact Euclidean transformations + OKLab color morph
    const useAffineFast = protoCount > 40 || chState.moving.length > 24;
    for (let mi = 0; mi < chState.moving.length; mi++) {
      const mv = chState.moving[mi];
      const colFrom = this.partColors[mv.from] || "#1B9488";
      const colTo = this.partColors[mv.to] || colFrom;
      const isFlip = mv.iso.type === "refl" || mv.iso.type === "glide";
      // Like flipping a painted two-sided card in 3D (demo.html), reveal the destination
      // face cleanly at edge-on (e = 0.5); for rotations/translations, blend in OKLCH!
      const col = isFlip ? (mv.e < 0.5 ? colFrom : colTo) : mixOklabHex(colFrom, colTo, mv.colorU);
      const absCp = isFlip ? Math.abs(Math.cos(Math.PI * mv.e)) : 1;

      ctx.save();
      if (useAffineFast) {
        // Fast exact 2D affine canvas transform using prebuilt Path2D (zero allocations!)
        const [a, b, c, d, tx, ty] = relIsoAffine2D(mv.iso, mv.e);
        ctx.transform(a, b, c, d, tx, ty);
        ctx.fillStyle = col;
        ctx.fill(this.partPaths[mv.from]);
        if (!dense) {
          ctx.strokeStyle = absCp > 0.12 ? (seam.stroke || "#FFFFFF") : col;
          ctx.lineWidth = absCp > 0.12 ? seam.width : seam.width * 1.4;
          ctx.stroke(this.partPaths[mv.from]);
        } else {
          ctx.strokeStyle = col;
          ctx.lineWidth = seam.width;
          ctx.stroke(this.partPaths[mv.from]);
        }
      } else {
        // Exact per-vertex SE(3) projection (identical 3D perspective fold to demo.html!)
        const movedPath = this._buildTransformedPath(mv.from, mv.iso, mv.e);
        ctx.fillStyle = col;
        ctx.fill(movedPath);
        if (isFlip && absCp < 0.25) {
          ctx.strokeStyle = col;
          ctx.lineWidth = (1.6 * (1 - absCp)) / scale;
          ctx.stroke(movedPath);
        } else {
          ctx.strokeStyle = seam.stroke || "#FFFFFF";
          ctx.lineWidth = seam.width * (isFlip ? Math.max(0.35, absCp) : 1.15);
          ctx.stroke(movedPath);
        }
      }
      ctx.restore();
    }

    // 4. Re-stroke clean outer border and draw minimal geometric cues on top
    this._drawOuterBorder(ctx, scale);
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
      ctx.fillStyle = "#FCFBF7";
      ctx.fillRect(0, 0, cssW, cssH);
      return;
    }

    // Mathematical generator choreography mode
    if (this.animMode === "ensemble" && this.animActive && this.choreography) {
      this._renderChoreographyFrame(ctx, cssW, cssH, dpr, pw, ph);
      return;
    }

    // Static / spotlight / single-part pair mode
    const staticKey = `${this.geom.id}|${cssW}|${cssH}|${dpr}|${this.zoom.toFixed(4)}|${this.panX.toFixed(1)}|${this.panY.toFixed(1)}|${this.selectedPart}|${this.colorByComponent ? 1 : 0}|${this.animActive && this.animMode === "pair" ? `${this.animSrc}:${this.animDst}` : "s"}`;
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
      const dense = this.geom.prototype.length > 60;
      const inkPrint = this.geom.id === "triangle-5-patrakeev" || this.geom.strokeStyle === "ink";
      const seam = this._seamStyle(scale, dense, this.geom.prototype.length > 250, inkPrint, this.geom.motions.length);
      const col = mixOklabHex(this.partColors[this.animSrc] || "#1B9488", this.partColors[this.animDst] || "#1B9488", e);

      ctx.save();
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.translate(cx, cy);
      ctx.scale(scale, -scale);
      ctx.lineJoin = "round";
      if (dense) {
        const [a, b, c, d, tx, ty] = relIsoAffine2D(iso, e);
        ctx.transform(a, b, c, d, tx, ty);
        ctx.fillStyle = col;
        ctx.fill(this.partPaths[this.animSrc]);
        ctx.strokeStyle = col;
        ctx.lineWidth = seam.width;
        ctx.stroke(this.partPaths[this.animSrc]);
      } else {
        const movedPath = this._buildTransformedPath(this.animSrc, iso, e);
        ctx.fillStyle = col;
        ctx.fill(movedPath);
        ctx.strokeStyle = seam.stroke || "#FFFFFF";
        ctx.lineWidth = seam.width;
        ctx.stroke(movedPath);
      }
      ctx.restore();

      // Draw exact rotation center or mirror axis cue for the pair
      ctx.save();
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.translate(cx, cy);
      ctx.scale(scale, -scale);
      const cueState = {
        centers: iso.type === "rot" && iso.centerDist <= 1.35 ? [{ cx: iso.cx, cy: iso.cy, alpha: 0.95 }] : [],
        axes: (iso.type === "refl" || iso.type === "glide") && iso.axisDist <= 1.0 ? [{ ax: iso.ax, ay: iso.ay, ux: iso.ux, uy: iso.uy, alpha: 0.95 }] : [],
      };
      this._drawGeometricCues(ctx, cueState, scale, [{ from: this.animSrc, to: this.animDst, iso, e, showSpoke: iso.type === "rot" }]);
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
    const inkPrint = this.geom.id === "triangle-5-patrakeev" || this.geom.strokeStyle === "ink";
    const dense = this.geom.prototype.length > 60;
    const lines = [
      `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${S} ${S}" width="${S}" height="${S}">`,
      `  <rect width="${S}" height="${S}" fill="#FCFBF7"/>`,
    ];
    for (let i = 0; i < k; i++) {
      const col = this.partColors[i] || "#1B9488";
      const d = this.renderedParts[i]
        .map((poly) => `M${poly.map(toSvg).join("L")}Z`)
        .join("");
      const st = dense ? col : inkPrint ? "#1E2D3D" : "#FFFFFF";
      const sw = dense ? "0.4" : inkPrint ? "1.1" : (k >= 60 ? "0.6" : "1.1");
      lines.push(`  <path d="${d}" fill="${col}" stroke="${st}" stroke-width="${sw}" stroke-linejoin="round"/>`);
    }
    const outerD = `M${this.geom.outer.map(toSvg).join("L")}Z`;
    lines.push(`  <path d="${outerD}" fill="none" stroke="#1D2D42" stroke-width="2.4" stroke-linejoin="round"/>`);
    lines.push(`</svg>`);
    return lines.join("\n");
  }
}
