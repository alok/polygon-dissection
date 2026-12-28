/**
 * Mathematically grounded symmetry-generator choreography engine.
 *
 * Instead of generic explosions or piling pieces together, every construction
 * animates according to its own Euclidean isometry group structure — modeled
 * directly on demo.html (tour paradigm) and dodecagon-motion.svg / octagon-motion.svg
 * (progressive orbit-generation paradigm):
 *
 *  - Tour paradigm (e.g. pentagon-4-dtq):
 *      Full -> dim background -> one active piece executes the exact sequence of
 *      3D reflections and off-center rotations around marked centers, returning to start -> Full.
 *
 *  - Progressive generator paradigm (dodecagon-9-dtq, octagon-6-dtq, Patrakeev,
 *    Kuyanov, Guzenko, parametric families, and general C_m / orbit constructions):
 *      Full -> dim unrevealed parts to crisp pastel ghost leaving seed vivid ->
 *      execute exact mathematical generator stages (central rotation, simultaneous
 *      mirror reflection across dashed axes, simultaneous off-center rotation around
 *      marked fixed points, glide reflection, or parallel strip translation),
 *      locking each newly generated part in place -> hold complete tiling.
 */

const EPS = 1e-4;

export function ease5(s) {
  const c = Math.max(0, Math.min(1, s));
  return c * c * c * (10 + c * (6 * c - 15));
}

function motionMatrix(m) {
  const rad = ((m.deg || 0) * Math.PI) / 180;
  const c = Math.cos(rad);
  const s = Math.sin(rad);
  const r = m.reflect ? -1 : 1;
  return [c, -s * r, s, c * r, m.tx || 0, m.ty || 0];
}

/**
 * Exact relative Euclidean isometry H = M_to o M_from^{-1}.
 * Optional angleOverrideDeg enforces clockwise/counterclockwise direction (e.g. -120 deg).
 */
export function computeRelIsometry(mFrom, mTo, angleOverrideDeg = null) {
  const [a1, b1, c1, d1, tx1, ty1] = motionMatrix(mFrom);
  const [a2, b2, c2, d2, tx2, ty2] = motionMatrix(mTo);
  // A1^{-1} = A1^T because A1 in O(2)
  const ia1 = a1, ib1 = c1, ic1 = b1, id1 = d1;
  const itx1 = -(ia1 * tx1 + ib1 * ty1);
  const ity1 = -(ic1 * tx1 + id1 * ty1);

  const A = a2 * ia1 + b2 * ic1;
  const B = a2 * ib1 + b2 * id1;
  const C = c2 * ia1 + d2 * ic1;
  const D = c2 * ib1 + d2 * id1;
  const tx = a2 * itx1 + b2 * ity1 + tx2;
  const ty = c2 * itx1 + d2 * ity1 + ty2;
  const det = A * D - B * C;

  if (det > 0) {
    let deg = (Math.atan2(C, A) * 180) / Math.PI;
    if (deg > 180) deg -= 360;
    if (deg <= -180) deg += 360;
    if (Math.abs(deg) < 1e-3 && angleOverrideDeg === null) {
      return {
        type: "trans",
        deg: 0,
        vx: tx,
        vy: ty,
        len: Math.hypot(tx, ty),
      };
    }
    if (angleOverrideDeg !== null) deg = angleOverrideDeg;
    // Exact fixed point (I - R) c = t
    const m00 = 1 - A, m01 = -B, m10 = -C, m11 = 1 - D;
    const dd = m00 * m11 - m01 * m10;
    const cx = Math.abs(dd) > 1e-10 ? (m11 * tx - m01 * ty) / dd : 0;
    const cy = Math.abs(dd) > 1e-10 ? (-m10 * tx + m00 * ty) / dd : 0;
    return {
      type: "rot",
      deg,
      cx,
      cy,
      centerDist: Math.hypot(cx, cy),
    };
  }

  // Improper isometry: reflection or glide reflection
  // A = cos(2*alpha), C = sin(2*alpha)
  let alpha = 0.5 * Math.atan2(C, A);
  if (alpha < 0) alpha += Math.PI;
  if (alpha >= Math.PI - 1e-6) alpha = 0;
  const ux = Math.cos(alpha), uy = Math.sin(alpha);
  const nx = -uy, ny = ux;
  const slide = tx * ux + ty * uy;
  const tPerp = tx * nx + ty * ny;
  const ax = 0.5 * tPerp * nx;
  const ay = 0.5 * tPerp * ny;
  return {
    type: Math.abs(slide) < 1e-3 ? "refl" : "glide",
    angleRad: alpha,
    angleDeg: (alpha * 180) / Math.PI,
    ux,
    uy,
    nx,
    ny,
    ax,
    ay,
    slide,
    axisDist: Math.abs(0.5 * tPerp),
  };
}

/**
 * Evaluate exact 2D (or perspective-projected 3D fold) image of world point `pt`
 * under relative isometry `iso` at eased progress `e` in [0, 1].
 * At e = 0 -> identity; at e = 1 -> exact target motion M_to(M_from^{-1}(pt)).
 */
export function applyRelIsoPoint(pt, iso, e) {
  const x = pt[0], y = pt[1];
  if (iso.type === "trans") {
    return [x + iso.vx * e, y + iso.vy * e];
  }
  if (iso.type === "rot") {
    const rad = (iso.deg * e * Math.PI) / 180;
    const c = Math.cos(rad), s = Math.sin(rad);
    const dx = x - iso.cx, dy = y - iso.cy;
    return [iso.cx + c * dx - s * dy, iso.cy + s * dx + c * dy];
  }
  // Reflection or glide reflection: exact 3D fold across mirror axis with subtle perspective
  const rx = x - iso.ax, ry = y - iso.ay;
  const pPar = rx * iso.ux + ry * iso.uy;
  const pPerp = rx * iso.nx + ry * iso.ny;
  const phi = Math.PI * e;
  const cp = Math.cos(phi), sp = Math.sin(phi);
  const newPerp = pPerp * cp;
  const zHeight = pPerp * sp;
  const wx = iso.ax + (pPar + iso.slide * e) * iso.ux + newPerp * iso.nx;
  const wy = iso.ay + (pPar + iso.slide * e) * iso.uy + newPerp * iso.ny;
  // Gentle perspective depth matching demo.html (camZ = 5.5 -> subtle 3D fold, exact at phi=0, pi)
  const camZ = 5.5;
  const k = camZ / (camZ - zHeight);
  return [wx * k, wy * k];
}

/**
 * Compute exact 2D affine matrix [a, b, c, d, tx, ty] for fast Canvas ctx.transform
 * rendering of rotations, translations, and orthographic 3D folds (for dense sprites).
 * Maps world (x, y) -> (a*x + c*y + tx, b*x + d*y + ty).
 */
export function relIsoAffine2D(iso, e) {
  if (iso.type === "trans") {
    return [1, 0, 0, 1, iso.vx * e, iso.vy * e];
  }
  if (iso.type === "rot") {
    const rad = (iso.deg * e * Math.PI) / 180;
    const c = Math.cos(rad), s = Math.sin(rad);
    const tx = iso.cx - c * iso.cx + s * iso.cy;
    const ty = iso.cy - s * iso.cx - c * iso.cy;
    return [c, s, -s, c, tx, ty];
  }
  // Orthographic fold scale(1, cos(pi*e)) in axis frame + slide along axis
  const cp = Math.cos(Math.PI * e);
  const ux = iso.ux, uy = iso.uy, nx = iso.nx, ny = iso.ny;
  // M = u u^T + cp * n n^T
  const a = ux * ux + cp * nx * nx;
  const b = ux * uy + cp * nx * ny;
  const c = ux * uy + cp * nx * ny;
  const d = uy * uy + cp * ny * ny;
  const sx = iso.slide * e * ux;
  const sy = iso.slide * e * uy;
  const tx = iso.ax + sx - (a * iso.ax + c * iso.ay);
  const ty = iso.ay + sy - (b * iso.ax + d * iso.ay);
  return [a, b, c, d, tx, ty];
}

function makeMove(motions, from, to, opts = {}) {
  return {
    from,
    to,
    iso: computeRelIsometry(motions[from], motions[to], opts.angleDeg ?? null),
    startFrac: opts.startFrac ?? 0,
    endFrac: opts.endFrac ?? 1,
    showSpoke: Boolean(opts.showSpoke),
  };
}

function finalizeTimeline(spec) {
  const { paradigm, seeds, acts, introHold = 0.75, fadeOut = 0.65, outroHold = 1.25 } = spec;
  const segments = [];
  let t = 0;

  // 1. Full assembled hold
  segments.push({ kind: "full_hold", t0: t, t1: (t += introHold) });
  // 2. Fade non-seed parts to soft pastel ghost
  segments.push({ kind: "fade_to_seed", t0: t, t1: (t += fadeOut) });

  // 3. Ordered mathematical acts
  for (let ai = 0; ai < acts.length; ai++) {
    const act = acts[ai];
    const dur = act.duration ?? 1.65;
    segments.push({ kind: "act", actIndex: ai, act, t0: t, t1: (t += dur) });
    const hold = act.holdAfter ?? 0.38;
    if (hold > 0) {
      segments.push({ kind: "act_hold", actIndex: ai, act, t0: t, t1: (t += hold) });
    }
  }

  // 4. For tour paradigm, fade back to full; for progressive, all parts are already locked in!
  if (paradigm === "tour") {
    segments.push({ kind: "fade_to_full", t0: t, t1: (t += fadeOut) });
  }
  segments.push({ kind: "full_hold", t0: t, t1: (t += outroHold) });

  return {
    paradigm,
    seeds: [...seeds],
    acts,
    segments,
    totalSec: t,
  };
}

/**
 * Evaluate choreography state at normalized time u in [0, 1].
 * Returns:
 *   - isFull: boolean (all parts 100% vivid, no cues)
 *   - ghostMix: number in [0, 1] (0 = all vivid, 1 = unrevealed parts in pastel ghost)
 *   - revealed: Set<number> (parts currently locked at 100% vivid)
 *   - moving: Array<{ from, to, iso, e, colorU, showSpoke }>
 *   - centers: Array<{ cx, cy, alpha, spokeTo? }>
 *   - axes: Array<{ ax, ay, ux, uy, alpha }>
 *   - fadeSourceAlpha: number (soft dimming of source parts during a wave, matching dodecagon.mp4)
 */
export function evalChoreography(choreo, u) {
  const clamped = Math.max(0, Math.min(1, u));
  const sec = clamped * choreo.totalSec;
  const revealed = new Set(choreo.seeds);

  // Locate current segment
  let seg = choreo.segments[choreo.segments.length - 1];
  for (let i = 0; i < choreo.segments.length; i++) {
    if (sec <= choreo.segments[i].t1 + 1e-9) {
      seg = choreo.segments[i];
      break;
    }
  }

  if (seg.kind === "full_hold") {
    return { isFull: true, ghostMix: 0, revealed, moving: [], centers: [], axes: [] };
  }

  const local = Math.max(0, Math.min(1, (sec - seg.t0) / Math.max(1e-6, seg.t1 - seg.t0)));

  if (seg.kind === "fade_to_seed") {
    return {
      isFull: false,
      ghostMix: ease5(local),
      revealed,
      moving: [],
      centers: [],
      axes: [],
    };
  }

  if (seg.kind === "fade_to_full") {
    if (choreo.paradigm === "tour") {
      // Last target is active until fade finishes
      const lastAct = choreo.acts[choreo.acts.length - 1];
      if (lastAct && lastAct.moves.length) {
        revealed.clear();
        revealed.add(lastAct.moves[0].to);
      }
    }
    return {
      isFull: false,
      ghostMix: 1 - ease5(local),
      revealed,
      moving: [],
      centers: [],
      axes: [],
    };
  }

  // Populate revealed set from completed prior acts
  const curIdx = seg.actIndex;
  if (choreo.paradigm === "progressive") {
    for (let i = 0; i < curIdx; i++) {
      for (const mv of choreo.acts[i].moves) revealed.add(mv.to);
    }
  } else {
    // Tour paradigm: only the current active stop is revealed
    revealed.clear();
    if (seg.kind === "act_hold") {
      for (const mv of seg.act.moves) revealed.add(mv.to);
    }
  }

  if (seg.kind === "act_hold") {
    if (choreo.paradigm === "progressive") {
      for (const mv of seg.act.moves) revealed.add(mv.to);
    }
    return { isFull: false, ghostMix: 1, revealed, moving: [], centers: [], axes: [] };
  }

  // Active act!
  const act = seg.act;
  const moving = [];
  const centers = [];
  const axes = [];
  const seenCenter = new Set();
  const seenAxis = new Set();

  // Gentle envelope for geometric cue lines & center dots
  const cueAlpha = Math.sin(Math.PI * Math.min(1, Math.max(0, local)));
  const cueEnv = Math.min(1, cueAlpha * 2.4);

  for (const mv of act.moves) {
    const span = Math.max(1e-4, mv.endFrac - mv.startFrac);
    const rawM = (local - mv.startFrac) / span;
    if (rawM <= 0) continue;
    if (rawM >= 1) {
      if (choreo.paradigm === "progressive") revealed.add(mv.to);
      continue;
    }
    const e = ease5(rawM);
    // In tour mode (like demo.html), 3D flip swaps color right at edge-on (e=0.5);
    // rotations blend color smoothly in the final quarter or smoothly across e.
    let colorU = e;
    if (choreo.paradigm === "tour") {
      if (mv.iso.type === "refl" || mv.iso.type === "glide") {
        colorU = e < 0.5 ? 0 : 1;
      } else {
        colorU = ease5(Math.max(0, Math.min(1, (rawM - 0.72) / 0.28)));
      }
    }
    moving.push({ from: mv.from, to: mv.to, iso: mv.iso, e, colorU, showSpoke: mv.showSpoke });

    // Collect deduplicated geometric cues (only when clean & few!)
    if (act.showCues !== false) {
      if (mv.iso.type === "rot" && centers.length < 6) {
        const ck = `${Math.round(mv.iso.cx * 100)},${Math.round(mv.iso.cy * 100)}`;
        if (!seenCenter.has(ck) && mv.iso.centerDist <= 1.25) {
          seenCenter.add(ck);
          centers.push({ cx: mv.iso.cx, cy: mv.iso.cy, alpha: cueEnv });
        }
      } else if ((mv.iso.type === "refl" || mv.iso.type === "glide") && axes.length < 6) {
        const ak = `${Math.round(mv.iso.angleDeg * 2)},${Math.round(mv.iso.ax * 100)},${Math.round(mv.iso.ay * 100)}`;
        if (!seenAxis.has(ak) && mv.iso.axisDist <= 0.95) {
          seenAxis.add(ak);
          axes.push({ ax: mv.iso.ax, ay: mv.iso.ay, ux: mv.iso.ux, uy: mv.iso.uy, alpha: cueEnv });
        }
      }
    }
  }

  return { isFull: false, ghostMix: 1, revealed, moving, centers, axes };
}

/* =========================================================================
 * Custom exact mathematical choreographies for signature constructions
 * ========================================================================= */

function buildPentagon4Tour(motions) {
  // Exact match to demo.html / pentagon.webp:
  // Full -> Red(2) -> 3D flip across vertical axis -> Teal(0) -> rot +144° about A -> Gold(1)
  // -> 3D flip across vertical axis -> Violet(3) -> rot +144° about A* -> Red(2) -> Full.
  return finalizeTimeline({
    paradigm: "tour",
    seeds: [2],
    introHold: 0.75,
    fadeOut: 0.65,
    outroHold: 0.95,
    acts: [
      { duration: 1.85, holdAfter: 0.55, moves: [makeMove(motions, 2, 0)] },
      { duration: 2.25, holdAfter: 0.55, moves: [makeMove(motions, 0, 1, { showSpoke: true })] },
      { duration: 1.85, holdAfter: 0.55, moves: [makeMove(motions, 1, 3)] },
      { duration: 2.25, holdAfter: 0.55, moves: [makeMove(motions, 3, 2, { showSpoke: true })] },
    ],
  });
}

function buildDodecagon9(motions) {
  // Exact match to dodecagon.mp4 / dodecagon-motion.svg:
  // Seed: Part 0 (Red).
  // Act 1: 0 -> 6 (-120° clockwise about origin)
  // Act 2: 6 -> 3 (-120° clockwise about origin) -> completes C_3 Orbit A {0, 6, 3}
  // Act 3: Simultaneous 3-axis 3D reflection {0->1, 3->4, 6->7} -> completes Orbit B
  // Act 4: Simultaneous 3-center -90° rotation {3->2, 6->5, 0->8} -> completes inner core Orbit C
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.65,
    outroHold: 1.5,
    acts: [
      { duration: 1.65, holdAfter: 0.22, moves: [makeMove(motions, 0, 6, { angleDeg: -120, showSpoke: true })] },
      { duration: 1.65, holdAfter: 0.45, moves: [makeMove(motions, 6, 3, { angleDeg: -120, showSpoke: true })] },
      {
        duration: 1.9,
        holdAfter: 0.55,
        moves: [
          makeMove(motions, 0, 1),
          makeMove(motions, 3, 4),
          makeMove(motions, 6, 7),
        ],
      },
      {
        duration: 2.1,
        holdAfter: 0.3,
        moves: [
          makeMove(motions, 3, 2, { angleDeg: -90, showSpoke: true }),
          makeMove(motions, 6, 5, { angleDeg: -90, showSpoke: true }),
          makeMove(motions, 0, 8, { angleDeg: -90, showSpoke: true }),
        ],
      },
    ],
  });
}

function buildOctagon6(motions) {
  // Exact match to octagon.mp4 / octagon-motion.svg:
  // Seed: Part 0 (Red).
  // Act 1: 0 -> 1 (+180° about origin)
  // Act 2: Simultaneous horizontal 3D reflection {0->2, 1->3}
  // Act 3: Simultaneous 2-center +45° rotation {0->4, 1->5}
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.65,
    outroHold: 1.5,
    acts: [
      { duration: 1.85, holdAfter: 0.45, moves: [makeMove(motions, 0, 1, { angleDeg: 180, showSpoke: false })] },
      {
        duration: 1.9,
        holdAfter: 0.55,
        moves: [
          makeMove(motions, 0, 2),
          makeMove(motions, 1, 3),
        ],
      },
      {
        duration: 2.1,
        holdAfter: 0.3,
        moves: [
          makeMove(motions, 0, 4, { angleDeg: 45 }),
          makeMove(motions, 1, 5, { angleDeg: 45 }),
        ],
      },
    ],
  });
}

function buildPatrakeev35(motions) {
  // Exact Patrakeev (3, 5) Euclidean generators:
  // Act 1: Vertical 3D reflection 0 -> 1
  // Act 2: Central -120° rotation 0 -> 3
  // Act 3: Pure lattice translation 0 -> 2
  // Act 4: Interior +120° rotation 2 -> 4 about (0, +0.200) on the symmetry axis
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    outroHold: 1.4,
    acts: [
      { duration: 1.5, holdAfter: 0.35, moves: [makeMove(motions, 0, 1)] },
      { duration: 1.5, holdAfter: 0.35, moves: [makeMove(motions, 0, 3, { angleDeg: -120, showSpoke: true })] },
      { duration: 1.3, holdAfter: 0.35, moves: [makeMove(motions, 0, 2)] },
      { duration: 1.6, holdAfter: 0.25, moves: [makeMove(motions, 2, 4, { angleDeg: 120, showSpoke: true })] },
    ],
  });
}

function buildKuyanovHex5(motions) {
  // Exact Kuyanov (6, 5):
  // Act 1: Pure central 3D reflection 0 -> 3 across the 120° diagonal
  // Act 2: Simultaneous 3 interior rotations from Part 3: +60° (->1), -60° (->4), 180° (->2)
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    outroHold: 1.4,
    acts: [
      { duration: 1.7, holdAfter: 0.45, moves: [makeMove(motions, 0, 3)] },
      {
        duration: 2.0,
        holdAfter: 0.3,
        moves: [
          makeMove(motions, 3, 1, { angleDeg: 60 }),
          makeMove(motions, 3, 4, { angleDeg: -60 }),
          makeMove(motions, 3, 2, { angleDeg: 180 }),
        ],
      },
    ],
  });
}

function buildKuyanovHex7(motions) {
  // Exact Kuyanov (6, 7):
  // Act 1-2: C_3 central rotation {0 -> 1 -> 6}
  // Act 3: Pure translation 0 -> 5 & interior half-turn 0 -> 4
  // Act 4: Reflections/glide 1 -> 2 (pure reflection!) & best parent -> 3
  // Find cleanest parent for part 3 among {0,1,4,5,6}
  let bestP3 = 6;
  let bestScore = Infinity;
  for (const cand of [0, 1, 4, 5, 6]) {
    const iso = computeRelIsometry(motions[cand], motions[3]);
    const sc = iso.type === "refl" ? iso.axisDist : iso.type === "rot" ? 0.5 + iso.centerDist : 2 + (iso.slide ? Math.abs(iso.slide) : 1);
    if (sc < bestScore) { bestScore = sc; bestP3 = cand; }
  }
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    outroHold: 1.4,
    acts: [
      { duration: 1.5, holdAfter: 0.2, moves: [makeMove(motions, 0, 1, { angleDeg: 120, showSpoke: true })] },
      { duration: 1.5, holdAfter: 0.4, moves: [makeMove(motions, 1, 6, { angleDeg: 120, showSpoke: true })] },
      {
        duration: 1.7,
        holdAfter: 0.4,
        moves: [
          makeMove(motions, 0, 5),
          makeMove(motions, 0, 4, { angleDeg: 180 }),
        ],
      },
      {
        duration: 1.85,
        holdAfter: 0.3,
        moves: [
          makeMove(motions, 1, 2),
          makeMove(motions, bestP3, 3),
        ],
      },
    ],
  });
}

function buildGuzenkoTri15(motions) {
  // Exact Guzenko (3, 15):
  // Act 1: Central C_3 rotation {0 -> 12 (+120°), 0 -> 13 (-120°)}
  // Act 2: Simultaneous 3-altitude reflections {0->6, 12->1, 13->14}
  // Act 3: Simultaneous pure lattice translations from {1, 6, 14} into the remaining 9 slots!
  const seeds3 = [1, 6, 14];
  const restMoves = [];
  for (let i = 0; i < motions.length; i++) {
    if ([0, 12, 13, 1, 6, 14].includes(i)) continue;
    // Match exact pure-translation parent among {1, 6, 14}
    let parent = seeds3[0];
    for (const s of seeds3) {
      const iso = computeRelIsometry(motions[s], motions[i]);
      if (iso.type === "trans") { parent = s; break; }
    }
    restMoves.push(makeMove(motions, parent, i));
  }
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.8,
    fadeOut: 0.6,
    outroHold: 1.4,
    acts: [
      {
        duration: 1.65,
        holdAfter: 0.35,
        moves: [
          makeMove(motions, 0, 12, { angleDeg: 120, showSpoke: true }),
          makeMove(motions, 0, 13, { angleDeg: -120, showSpoke: true }),
        ],
      },
      {
        duration: 1.75,
        holdAfter: 0.4,
        moves: [
          makeMove(motions, 0, 6),
          makeMove(motions, 12, 1),
          makeMove(motions, 13, 14),
        ],
      },
      {
        duration: 1.8,
        holdAfter: 0.3,
        showCues: false,
        moves: restMoves,
      },
    ],
  });
}

function buildParamHex2m(motions) {
  // Exact Kuyanov (6, 2m):
  // Left m strips (0..m-1) are parallel translations by j*v_3.
  // Right m strips (m..2m-1) are the EXACT 60°-diagonal reflections of Left 0..m-1!
  const m = motions.length / 2;
  const acts = [];
  if (m > 1) {
    const transMoves = [];
    for (let j = 1; j < m; j++) {
      const sf = ((j - 1) / m) * 0.48;
      const ef = Math.min(1, sf + 0.52);
      transMoves.push(makeMove(motions, 0, j, { startFrac: sf, endFrac: ef }));
    }
    acts.push({ duration: 1.9, holdAfter: 0.45, showCues: false, moves: transMoves });
  }
  const reflMoves = [];
  for (let j = 0; j < m; j++) {
    reflMoves.push(makeMove(motions, j, m + j));
  }
  acts.push({ duration: 2.0, holdAfter: 0.35, moves: reflMoves });
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.75,
    fadeOut: 0.55,
    outroHold: 1.4,
    acts,
  });
}

function buildParamHexTs2(geom, partCenters) {
  // Exact Clarke / Weber width-3 shells + Libra parallel slicing for (6, t*s^2)!
  const motions = geom.motions;
  const match = /^param-hex-ts2-(\d+)-(\d+)$/.exec(geom.id || "");
  if (!match) return null;
  const s = Number(match[1]);
  const t = Number(match[2]);
  const effS = s === 4 ? 2 : s;
  const effT = s === 4 ? 4 * t : t;
  const numHooks = effS * effS;
  if (numHooks * effT !== motions.length) return null;

  // Compute centroid radius of each hook (average of its effT slices)
  const hookRadii = [];
  for (let h = 0; h < numHooks; h++) {
    let sx = 0, sy = 0;
    for (let j = 0; j < effT; j++) {
      const c = partCenters[h * effT + j] || [0, 0];
      sx += c[0]; sy += c[1];
    }
    hookRadii.push({ h, r: Math.hypot(sx / effT, sy / effT), cx: sx / effT, cy: sy / effT });
  }
  // Pick the hook closest to the origin as the seed hook!
  hookRadii.sort((a, b) => a.r - b.r);
  const seedHook = hookRadii[0].h;

  const acts = [];
  // Act 1 (when effT > 1): Parallel slicing inside seedHook (slice 0 -> slices 1..effT-1)
  if (effT > 1) {
    const sliceMoves = [];
    for (let j = 1; j < effT; j++) {
      const sf = ((j - 1) / effT) * 0.42;
      const ef = Math.min(1, sf + 0.58);
      sliceMoves.push(makeMove(motions, seedHook * effT, seedHook * effT + j, { startFrac: sf, endFrac: ef }));
    }
    acts.push({ duration: 1.45, holdAfter: 0.35, showCues: false, moves: sliceMoves });
  }

  // Group remaining hooks into 2-4 concentric shells by radial distance (mirroring Clarke's shell induction)
  const remaining = hookRadii.slice(1);
  const numShells = numHooks <= 9 ? 2 : numHooks <= 36 ? 3 : 4;
  const litHooks = [seedHook];
  const perShell = Math.ceil(remaining.length / numShells);

  for (let sh = 0; sh < numShells; sh++) {
    const batch = remaining.slice(sh * perShell, (sh + 1) * perShell);
    if (!batch.length) continue;
    const moves = [];
    // Sort batch azimuthally for a graceful wave around the ring
    batch.sort((a, b) => Math.atan2(a.cy, a.cx) - Math.atan2(b.cy, b.cx));
    batch.forEach((item, bi) => {
      // Find closest lit hook with the same orientation (pure translation) or minimal rotation
      let bestParent = litHooks[0];
      let bestScore = Infinity;
      const mDst = motions[item.h * effT];
      for (const lh of litHooks) {
        const mSrc = motions[lh * effT];
        const iso = computeRelIsometry(mSrc, mDst);
        const dc = Math.hypot(item.cx - hookRadii.find((x) => x.h === lh).cx, item.cy - hookRadii.find((x) => x.h === lh).cy);
        let sc = dc;
        if (iso.type === "trans") sc *= 0.85;
        else if (iso.type === "rot") sc += Math.abs(iso.deg) / 240 + iso.centerDist * 0.35;
        else sc += 1.4;
        if (sc < bestScore) { bestScore = sc; bestParent = lh; }
      }
      const sf = batch.length > 1 ? (bi / batch.length) * 0.38 : 0;
      const ef = Math.min(1, sf + 0.62);
      // Move ALL effT slices of bestParent hook together rigidly onto item.h!
      for (let j = 0; j < effT; j++) {
        moves.push(makeMove(motions, bestParent * effT + j, item.h * effT + j, { startFrac: sf, endFrac: ef }));
      }
    });
    for (const item of batch) litHooks.push(item.h);
    acts.push({
      duration: sh === 0 ? 1.7 : 1.55,
      holdAfter: sh < numShells - 1 ? 0.25 : 0.3,
      showCues: numHooks <= 9 && sh === 0,
      moves,
    });
  }

  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [seedHook * effT],
    introHold: 0.75,
    fadeOut: 0.55,
    outroHold: 1.4,
    acts,
  });
}

/* =========================================================================
 * General Automatic Symmetry-Group Decomposer (C_m sector + generator waves)
 * ========================================================================= */

function findMotionMatch(motions, deg, reflect, tx, ty) {
  const normDeg = ((deg % 360) + 360) % 360;
  for (let i = 0; i < motions.length; i++) {
    const m = motions[i];
    if (Boolean(m.reflect) !== Boolean(reflect)) continue;
    let dd = Math.abs((((m.deg || 0) % 360) + 360) % 360 - normDeg);
    if (dd > 180) dd = 360 - dd;
    if (dd < 0.08 && Math.hypot((m.tx || 0) - tx, (m.ty || 0) - ty) < 1e-3) {
      return i;
    }
  }
  return -1;
}

function detectCentralRotationOrder(motions) {
  const k = motions.length;
  // Find largest m | k (m >= 2) such that rotating every motion by 360/m around origin stays in motions
  const divs = [];
  for (let m = k; m >= 2; m--) {
    if (k % m === 0) divs.push(m);
  }
  for (const m of divs) {
    const stepDeg = 360 / m;
    const rad = (stepDeg * Math.PI) / 180;
    const c = Math.cos(rad), s = Math.sin(rad);
    const perm = new Int32Array(k);
    let ok = true;
    for (let i = 0; i < k; i++) {
      const mo = motions[i];
      const ntx = c * (mo.tx || 0) - s * (mo.ty || 0);
      const nty = s * (mo.tx || 0) + c * (mo.ty || 0);
      const hit = findMotionMatch(motions, (mo.deg || 0) + stepDeg, mo.reflect, ntx, nty);
      if (hit === -1) { ok = false; break; }
      perm[i] = hit;
    }
    if (ok) return { order: m, perm };
  }
  return null;
}

function scoreIso(iso) {
  // Lower score = cleaner, more natural Euclidean generator
  if (iso.type === "rot") {
    if (iso.centerDist < 0.02) return 0.1 + Math.abs(iso.deg) / 720;
    return 0.55 + iso.centerDist * 0.7 + Math.abs(iso.deg) / 360;
  }
  if (iso.type === "refl") {
    return 0.25 + iso.axisDist * 0.5;
  }
  if (iso.type === "trans") {
    return 0.5 + iso.len * 0.5;
  }
  // Glide reflection
  return 0.85 + iso.axisDist * 0.4 + Math.abs(iso.slide) * 0.5;
}

function isoBucketKey(iso) {
  if (iso.type === "rot") {
    const cent = iso.centerDist < 0.03 ? "O" : "off";
    return `rot:${cent}:${Math.round(iso.deg / 3) * 3}`;
  }
  if (iso.type === "refl") {
    return `refl:${iso.axisDist < 0.03 ? "O" : "off"}`;
  }
  if (iso.type === "trans") return "trans";
  return `glide:${Math.round(Math.abs(iso.slide) * 20)}`;
}

function buildWaveActsForSubset(motions, subset, seedIdx) {
  const lit = new Set([seedIdx]);
  const remaining = new Set(subset);
  remaining.delete(seedIdx);
  const acts = [];

  while (remaining.size > 0 && acts.length < 6) {
    // For each unlit target in subset, find best parent among lit
    const bestFor = [];
    for (const dst of remaining) {
      let bestP = -1, bestIso = null, bestSc = Infinity;
      for (const src of lit) {
        const iso = computeRelIsometry(motions[src], motions[dst]);
        const sc = scoreIso(iso);
        if (sc < bestSc) { bestSc = sc; bestP = src; bestIso = iso; }
      }
      bestFor.push({ from: bestP, to: dst, iso: bestIso, score: bestSc, bucket: isoBucketKey(bestIso) });
    }

    // Group by generator bucket; pick the bucket with the best (lowest) min score
    const buckets = new Map();
    for (const item of bestFor) {
      if (!buckets.has(item.bucket)) buckets.set(item.bucket, []);
      buckets.get(item.bucket).push(item);
    }
    let chosenBucket = null;
    let bestBucketScore = Infinity;
    for (const [bk, arr] of buckets) {
      const minS = Math.min(...arr.map((x) => x.score));
      // Slight preference for larger simultaneous symmetry waves
      const rank = minS - Math.min(0.18, arr.length * 0.025);
      if (rank < bestBucketScore) { bestBucketScore = rank; chosenBucket = arr; }
    }

    // If too many remaining after 4 waves, sweep all remaining in one clean final wave
    const wave = acts.length >= 4 ? bestFor : chosenBucket;
    const moves = wave.map((w, wi) => ({
      from: w.from,
      to: w.to,
      iso: w.iso,
      startFrac: wave.length > 6 ? (wi / wave.length) * 0.35 : 0,
      endFrac: wave.length > 6 ? Math.min(1, (wi / wave.length) * 0.35 + 0.65) : 1,
      showSpoke: wave.length <= 3 && w.iso.type === "rot" && w.iso.centerDist < 0.7,
    }));
    for (const w of wave) {
      lit.add(w.to);
      remaining.delete(w.to);
    }
    acts.push({
      duration: wave.length === 1 ? 1.55 : 1.85,
      holdAfter: remaining.size > 0 ? 0.38 : 0.3,
      showCues: wave.length <= 6,
      moves,
    });
  }
  return acts;
}

function buildAutomaticChoreography(geom, partCenters) {
  const motions = geom.motions;
  const k = motions.length;
  if (k <= 1) {
    return finalizeTimeline({ paradigm: "progressive", seeds: [0], acts: [] });
  }

  // Step 1: Detect maximal central rotational symmetry C_m
  const rotSym = detectCentralRotationOrder(motions);
  if (rotSym && rotSym.order >= 3) {
    const m = rotSym.order;
    const perm = rotSym.perm;
    const r = k / m; // parts per fundamental sector

    // Partition motions into r C_m-orbits; pick one representative per orbit closest in angle to part 0
    const orbits = [];
    const visited = new Uint8Array(k);
    for (let i = 0; i < k; i++) {
      if (visited[i]) continue;
      const orb = [];
      let cur = i;
      for (let s = 0; s < m; s++) {
        visited[cur] = 1;
        orb.push(cur);
        cur = perm[cur];
      }
      orbits.push(orb);
    }

    // Pick sector 0 representatives: part 0, plus for every other orbit the element closest to part 0!
    const c0 = partCenters[0] || [1, 0];
    const sector0 = [0];
    for (let oi = 1; oi < orbits.length; oi++) {
      let best = orbits[oi][0], bestD = Infinity;
      for (const idx of orbits[oi]) {
        const ci = partCenters[idx] || [0, 0];
        const d = Math.hypot(ci[0] - c0[0], ci[1] - c0[1]);
        if (d < bestD) { bestD = d; best = idx; }
      }
      sector0.push(best);
    }

    const acts = [];
    // Part A: If r > 1 and r <= 12, build ONE fundamental sector first (showing the non-trivial generator!)
    if (r > 1 && r <= 12) {
      acts.push(...buildWaveActsForSubset(motions, sector0, 0));
    }

    // Part B: Rotate the completed fundamental sector around origin (0, 0) by 2*pi/m!
    const baseSector = (r > 1 && r <= 12) ? sector0 : [0];
    if (m <= 4 && r <= 12) {
      // Step around the circle like dodecagon.mp4 (m-1 crisp steps!)
      let prevSector = baseSector;
      const stepDeg = 360 / m;
      for (let step = 1; step < m; step++) {
        const nextSector = prevSector.map((idx) => perm[idx]);
        acts.push({
          duration: 1.5,
          holdAfter: step < m - 1 ? 0.2 : 0.35,
          showCues: true,
          moves: prevSector.map((from, bi) =>
            makeMove(motions, from, nextSector[bi], { angleDeg: stepDeg, showSpoke: bi === 0 })
          ),
        });
        prevSector = nextSector;
      }
    } else if (r <= 12) {
      // Fan all m-1 rotated copies of the fundamental sector cleanly around (0, 0)!
      const fanMoves = [];
      let curSector = baseSector;
      for (let step = 1; step < m; step++) {
        curSector = curSector.map((idx) => perm[idx]);
        let ang = (360 * step) / m;
        if (ang > 180) ang -= 360;
        const sf = ((step - 1) / (m - 1)) * 0.28;
        const ef = Math.min(1, sf + 0.72);
        for (let bi = 0; bi < baseSector.length; bi++) {
          fanMoves.push(
            makeMove(motions, baseSector[bi], curSector[bi], { angleDeg: ang, startFrac: sf, endFrac: ef })
          );
        }
      }
      acts.push({ duration: 2.25, holdAfter: 0.35, showCues: true, moves: fanMoves });
    }

    // If r > 12 (rare), just fall through to general waves
    if (r <= 12) {
      return finalizeTimeline({
        paradigm: "progressive",
        seeds: [0],
        introHold: 0.75,
        fadeOut: 0.55,
        outroHold: 1.4,
        acts,
      });
    }
  }

  // Fallback: general generator-wave decomposition across all k parts
  const allIndices = Array.from({ length: k }, (_, i) => i);
  const acts = buildWaveActsForSubset(motions, allIndices, 0);
  return finalizeTimeline({
    paradigm: "progressive",
    seeds: [0],
    introHold: 0.75,
    fadeOut: 0.55,
    outroHold: 1.4,
    acts,
  });
}

/**
 * Main entry point: build the exact mathematical choreography for `geom`.
 */
export function buildChoreography(geom, partCenters) {
  if (!geom || !geom.motions || geom.motions.length <= 1) {
    return finalizeTimeline({ paradigm: "progressive", seeds: [0], acts: [] });
  }
  const id = geom.id || "";
  const motions = geom.motions;

  if (id === "pentagon-4-dtq" && motions.length === 4) return buildPentagon4Tour(motions);
  if (id === "dodecagon-9-dtq" && motions.length === 9) return buildDodecagon9(motions);
  if (id === "octagon-6-dtq" && motions.length === 6) return buildOctagon6(motions);
  if (id === "triangle-5-patrakeev" && motions.length === 5) return buildPatrakeev35(motions);
  if (id === "hexagon-5-kuyanov" && motions.length === 5) return buildKuyanovHex5(motions);
  if (id === "hexagon-7-kuyanov" && motions.length === 7) return buildKuyanovHex7(motions);
  if (id === "triangle-15-guzenko" && motions.length === 15) return buildGuzenkoTri15(motions);
  if (id.startsWith("param-kuyanov-hex-")) return buildParamHex2m(motions);
  if (id.startsWith("param-hex-ts2-")) {
    const res = buildParamHexTs2(geom, partCenters);
    if (res) return res;
  }

  return buildAutomaticChoreography(geom, partCenters);
}
