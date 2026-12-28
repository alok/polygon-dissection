/**
 * Perceptual OKLab / OKLCH geometric coloring engine for regular polygon dissections.
 *
 * Absorbs the repository's local OKLCH design methodology (dodecagon-9-dissection/colorlib.py
 * & palettes.py):
 *  - Exact Björn Ottosson OKLab / OKLCH math with binary-search sRGB gamut clamping
 *    (C <= 0.90 * cmax(L, h)) so hues never clip, muddy, or shift unpredictably.
 *  - Warm-on-light hue drift inside each archival mineral family so stepped shades
 *    stay luminous and effortlessly legible on warm vellum (#FCFBF7).
 *  - Structure-aware grouping (parallel bundles, concentric shells/rings, symmetry
 *    orbits, orientation halves) paired with edge-length-weighted DSATUR graph coloring
 *    maximizing perceptual OKLab separation and lightness contrast across shared edges.
 */

export const FAMILY_ORDER = ["warm", "cool", "sage", "plum", "indigo"];

// Archival OKLCH family definitions (hue center in deg, hue drift from dark->light, chroma cap, L range)
const FAMILY_SPECS = {
  warm:   { h: 36,  drift: 44,  c: 0.135, lMin: 0.44, lMax: 0.84 }, // crimson-terracotta -> ochre-gold
  cool:   { h: 212, drift: -40, c: 0.105, lMin: 0.36, lMax: 0.80 }, // prussian navy -> cerulean -> seafoam
  sage:   { h: 146, drift: -26, c: 0.108, lMin: 0.40, lMax: 0.82 }, // forest pine -> sage -> warm olive
  plum:   { h: 332, drift: 30,  c: 0.112, lMin: 0.38, lMax: 0.80 }, // aubergine -> mauve -> rose blush
  indigo: { h: 266, drift: -18, c: 0.115, lMin: 0.38, lMax: 0.81 }, // deep cobalt -> periwinkle -> sky
};

// Curated distinct palette for small k <= 7 (echoing demo.html & editorial plates)
export const CURATED_SMALL = [
  "#1B9488", // mineral teal
  "#D34754", // vermilion crimson
  "#E0A22E", // ochre gold
  "#6E5CC0", // royal violet
  "#266294", // prussian blue
  "#C45982", // carmine rose
  "#4D8C54", // botanical sage
];

export function hexToRgb(hex) {
  const h = hex.replace("#", "");
  return [
    parseInt(h.slice(0, 2), 16),
    parseInt(h.slice(2, 4), 16),
    parseInt(h.slice(4, 6), 16),
  ];
}

export function rgbToHex([r, g, b]) {
  const clamp = (v) => Math.max(0, Math.min(255, Math.round(v)));
  return (
    "#" +
    [clamp(r), clamp(g), clamp(b)]
      .map((v) => v.toString(16).padStart(2, "0"))
      .join("")
  );
}

function srgbToLinear(c) {
  const v = c / 255;
  return v <= 0.04045 ? v / 12.92 : Math.pow((v + 0.055) / 1.055, 2.4);
}

function linearToSrgb(v) {
  const c = v <= 0.0031308 ? 12.92 * v : 1.055 * Math.pow(Math.max(0, Math.min(1, v)), 1 / 2.4) - 0.055;
  return Math.max(0, Math.min(255, Math.round(c * 255)));
}

// Björn Ottosson OKLab matrices (identical to dodecagon-9-dissection/colorlib.py)
function linRgbToOklab(r, g, b) {
  const l = Math.cbrt(0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b);
  const m = Math.cbrt(0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b);
  const s = Math.cbrt(0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b);
  return [
    0.2104542553 * l + 0.7936177850 * m - 0.0040720468 * s,
    1.9779984951 * l - 2.4285922050 * m + 0.4505937099 * s,
    0.0259040371 * l + 0.7827717662 * m - 0.8086757660 * s,
  ];
}

function oklabToLinRgb(L, a, b) {
  const l_ = L + 0.3963377774 * a + 0.2158037573 * b;
  const m_ = L - 0.1055613458 * a - 0.0638541728 * b;
  const s_ = L - 0.0894841775 * a - 1.2914855480 * b;
  const l = l_ * l_ * l_;
  const m = m_ * m_ * m_;
  const s = s_ * s_ * s_;
  return [
    +4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
    -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
    -0.0041960863 * l - 0.7034186147 * m + 1.7076147010 * s,
  ];
}

function inSrgbGamut(L, C, hRad) {
  const [r, g, b] = oklabToLinRgb(L, C * Math.cos(hRad), C * Math.sin(hRad));
  return r >= -1e-6 && r <= 1 + 1e-6 && g >= -1e-6 && g <= 1 + 1e-6 && b >= -1e-6 && b <= 1 + 1e-6;
}

const CMAX_CACHE = new Map();
function oklchCmax(L, hDeg) {
  const key = `${Math.round(L * 200)}:${Math.round(((hDeg % 360) + 360) % 360)}`;
  let v = CMAX_CACHE.get(key);
  if (v !== undefined) return v;
  const hRad = (hDeg * Math.PI) / 180;
  let lo = 0, hi = 0.38;
  for (let i = 0; i < 18; i++) {
    const mid = 0.5 * (lo + hi);
    if (inSrgbGamut(L, mid, hRad)) lo = mid;
    else hi = mid;
  }
  CMAX_CACHE.set(key, lo);
  return lo;
}

export function oklchToHex(L, C, hDeg) {
  const cClamped = Math.min(C, 0.92 * oklchCmax(L, hDeg));
  const hRad = (hDeg * Math.PI) / 180;
  const [r, g, b] = oklabToLinRgb(L, cClamped * Math.cos(hRad), cClamped * Math.sin(hRad));
  return rgbToHex([linearToSrgb(r), linearToSrgb(g), linearToSrgb(b)]);
}

const OKLAB_CACHE = new Map();
export function cachedOklab(hex) {
  let lab = OKLAB_CACHE.get(hex);
  if (!lab) {
    const [r, g, b] = hexToRgb(hex).map(srgbToLinear);
    lab = linRgbToOklab(r, g, b);
    OKLAB_CACHE.set(hex, lab);
  }
  return lab;
}

export function hexToLab(hex) {
  return cachedOklab(hex);
}

/**
 * Blend a hex color cleanly toward white (w = 0 -> original, w = 1 -> #ffffff).
 * Matches the crisp pastel ghost background in dodecagon-motion.svg and octagon-motion.svg.
 */
export function mixWithWhite(hex, w) {
  const [r, g, b] = hexToRgb(hex);
  const inv = 1 - w;
  return rgbToHex([r * inv + 255 * w, g * inv + 255 * w, b * inv + 255 * w]);
}

/**
 * Smooth luminous OKLCH polar interpolation (shorter hue arc) between two hex colors,
 * keeping chroma vivid so complementary pairs (e.g. red -> cyan) never wash out to gray.
 */
export function mixOklabHex(hexA, hexB, u) {
  if (u <= 1e-3) return hexA;
  if (u >= 1 - 1e-3) return hexB;
  const a = cachedOklab(hexA);
  const b = cachedOklab(hexB);
  const L = a[0] + (b[0] - a[0]) * u;
  const Ca = Math.hypot(a[1], a[2]);
  const Cb = Math.hypot(b[1], b[2]);
  if (Ca < 0.015 || Cb < 0.015) {
    const ca = a[1] + (b[1] - a[1]) * u;
    const cb = a[2] + (b[2] - a[2]) * u;
    const [lr, lg, lb] = oklabToLinRgb(L, ca, cb);
    return rgbToHex([linearToSrgb(lr), linearToSrgb(lg), linearToSrgb(lb)]);
  }
  const ha = (Math.atan2(a[2], a[1]) * 180) / Math.PI;
  const hb = (Math.atan2(b[2], b[1]) * 180) / Math.PI;
  let dh = hb - ha;
  if (dh > 180) dh -= 360;
  if (dh < -180) dh += 360;
  const h = ha + dh * u;
  const C = Ca + (Cb - Ca) * u;
  return oklchToHex(L, C, h);
}

/**
 * Perceptual OKLab distance (scaled x100 for compatibility; plus extra lightness weight
 * so adjacent shapes always preserve crisp luminance edges even for color-vision deficiency).
 */
export function deltaE(hex1, hex2) {
  const a = cachedOklab(hex1);
  const b = cachedOklab(hex2);
  const dL = a[0] - b[0];
  const da = a[1] - b[1];
  const db = a[2] - b[2];
  return 100 * Math.sqrt(1.35 * dL * dL + da * da + db * db);
}

const SAMPLE_CACHE = new Map();

/**
 * Sample `count` perceptually balanced analogous colors from a curated OKLCH mineral family.
 * Automatically adds a gentle odd/even lightness alternation for dense counts (>= 7)
 * so even very thin adjacent parallel strips remain effortlessly distinguishable.
 */
export function sampleFamily(familyName, count, opts = {}) {
  const { reverse = false, zigzag = true } = opts;
  if (count <= 0) return [];
  const cKey = `${familyName}|${count}|${reverse ? 1 : 0}|${zigzag ? 1 : 0}`;
  const hit = SAMPLE_CACHE.get(cKey);
  if (hit) return [...hit];

  const spec = FAMILY_SPECS[familyName] || FAMILY_SPECS.warm;
  const out = [];
  if (count === 1) {
    const L = 0.5 * (spec.lMin + spec.lMax);
    out.push(oklchToHex(L, spec.c, spec.h));
  } else {
    for (let i = 0; i < count; i++) {
      const u = i / (count - 1); // 0 (deep) -> 1 (luminous)
      let L = spec.lMin + (spec.lMax - spec.lMin) * u;
      const h = spec.h + spec.drift * (u - 0.5);
      // Slight bell-shaped chroma boost in midtones, gentle lightness ripple on dense strips
      const midBoost = 1 - 0.18 * Math.pow(2 * u - 1, 2);
      if (zigzag && count >= 7) {
        const amp = count >= 12 ? 0.052 : 0.042;
        L += i % 2 === 0 ? -amp : amp;
        L = Math.max(0.32, Math.min(0.88, L));
      }
      out.push(oklchToHex(L, spec.c * midBoost, h));
    }
  }
  const result = reverse ? out.reverse() : out;
  SAMPLE_CACHE.set(cKey, result);
  return [...result];
}

/**
 * High-contrast cyclic tone pool (4 or 5 OKLCH stops) within one family,
 * ordered so consecutive picks jump sharply across both lightness and hue.
 */
export function familyRingPool(familyName, poolSize = 4) {
  const s = sampleFamily(familyName, poolSize, { zigzag: false });
  if (poolSize === 5) return [s[0], s[3], s[1], s[4], s[2]];
  return [s[0], s[2], s[1], s[3]];
}

/**
 * Exact edge-adjacency graph for a list of parts (each part is an array of 2D polygons).
 * Detects shared edges AND T-junction partial-edge contacts while ignoring pure
 * point/vertex contacts. Falls back cleanly on very dense dissections.
 */
export function buildPartAdjacency(renderedParts) {
  const k = renderedParts.length;
  const adj = Array.from({ length: k }, () => new Set());
  if (k <= 1) return adj;

  let totalEdges = 0;
  for (let i = 0; i < k; i++) {
    for (const poly of renderedParts[i]) totalEdges += poly.length;
  }

  if (totalEdges <= 2400) {
    const eps = 2.2e-3;
    const minOverlap = 5e-3;
    const segsByPart = [];
    const partBBox = [];

    for (let i = 0; i < k; i++) {
      const segs = [];
      let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
      for (const poly of renderedParts[i]) {
        const m = poly.length;
        for (let e = 0; e < m; e++) {
          const p = poly[e];
          const q = poly[(e + 1) % m];
          const dx = q[0] - p[0];
          const dy = q[1] - p[1];
          const len = Math.hypot(dx, dy);
          if (len < 1e-6) continue;
          const x0 = Math.min(p[0], q[0]);
          const x1 = Math.max(p[0], q[0]);
          const y0 = Math.min(p[1], q[1]);
          const y1 = Math.max(p[1], q[1]);
          if (x0 < minX) minX = x0;
          if (x1 > maxX) maxX = x1;
          if (y0 < minY) minY = y0;
          if (y1 > maxY) maxY = y1;
          segs.push([p[0], p[1], q[0], q[1], dx / len, dy / len, len, x0, x1, y0, y1]);
        }
      }
      segsByPart.push(segs);
      partBBox.push([minX, maxX, minY, maxY]);
    }

    for (let i = 0; i < k; i++) {
      const bi = partBBox[i];
      const si = segsByPart[i];
      for (let j = i + 1; j < k; j++) {
        const bj = partBBox[j];
        if (bi[1] + eps < bj[0] || bj[1] + eps < bi[0] || bi[3] + eps < bj[2] || bj[3] + eps < bi[2]) {
          continue;
        }
        const sj = segsByPart[j];
        let touches = false;
        for (let a = 0; a < si.length && !touches; a++) {
          const sa = si[a];
          for (let b = 0; b < sj.length; b++) {
            const sb = sj[b];
            if (sa[8] + eps < sb[7] || sb[8] + eps < sa[7] || sa[10] + eps < sb[9] || sb[10] + eps < sa[9]) {
              continue;
            }
            const cross = Math.abs(sa[4] * sb[5] - sa[5] * sb[4]);
            if (cross > 0.025) continue;
            const perp = Math.abs((sb[0] - sa[0]) * sa[5] - (sb[1] - sa[1]) * sa[4]);
            if (perp > eps) continue;
            const t0 = (sb[0] - sa[0]) * sa[4] + (sb[1] - sa[1]) * sa[5];
            const t1 = (sb[2] - sa[0]) * sa[4] + (sb[3] - sa[1]) * sa[5];
            const lo = Math.max(0, Math.min(t0, t1));
            const hi = Math.min(sa[6], Math.max(t0, t1));
            if (hi - lo > minOverlap) {
              touches = true;
              break;
            }
          }
        }
        if (touches) {
          adj[i].add(j);
          adj[j].add(i);
        }
      }
    }
    return adj;
  }

  // Fast quantized shared-vertex fallback for very dense polygons
  const vMap = new Map();
  for (let i = 0; i < k; i++) {
    for (const poly of renderedParts[i]) {
      for (const [x, y] of poly) {
        const key = `${Math.round(x * 400)},${Math.round(y * 400)}`;
        let set = vMap.get(key);
        if (!set) {
          set = new Set();
          vMap.set(key, set);
        }
        set.add(i);
      }
    }
  }
  const pairHits = new Map();
  for (const set of vMap.values()) {
    if (set.size < 2 || set.size > 12) continue;
    const arr = [...set];
    for (let a = 0; a < arr.length; a++) {
      for (let b = a + 1; b < arr.length; b++) {
        const u = Math.min(arr[a], arr[b]);
        const v = Math.max(arr[a], arr[b]);
        const pk = u * k + v;
        const cnt = (pairHits.get(pk) || 0) + 1;
        pairHits.set(pk, cnt);
        if (cnt === 2) {
          adj[u].add(v);
          adj[v].add(u);
        }
      }
    }
  }
  return adj;
}

/**
 * DSATUR graph coloring into indices [0..numColors-1].
 */
export function dsaturGraphColor(nNodes, adj, numColors, preferIdx = null, distMatrix = null) {
  const color = new Int32Array(nNodes).fill(-1);
  const sat = Array.from({ length: nNodes }, () => new Set());
  const deg = Array.from({ length: nNodes }, (_, i) => adj[i].size);

  for (let step = 0; step < nNodes; step++) {
    let best = -1;
    let bestSat = -1;
    let bestDeg = -1;
    for (let i = 0; i < nNodes; i++) {
      if (color[i] !== -1) continue;
      const s = sat[i].size;
      if (s > bestSat || (s === bestSat && deg[i] > bestDeg)) {
        best = i;
        bestSat = s;
        bestDeg = deg[i];
      }
    }
    if (best === -1) break;

    const used = new Set();
    for (const nb of adj[best]) {
      if (color[nb] !== -1) used.add(color[nb]);
    }
    const pref = preferIdx ? ((preferIdx(best) % numColors) + numColors) % numColors : 0;

    let chosen = -1;
    if (distMatrix) {
      let bestScore = -1;
      for (let off = 0; off < numColors; off++) {
        const c = (pref + off) % numColors;
        if (used.has(c)) continue;
        let minD = 999;
        for (const nb of adj[best]) {
          if (color[nb] !== -1) minD = Math.min(minD, distMatrix[c][color[nb]]);
        }
        const score = minD + (off === 0 ? 1.8 : 0);
        if (score > bestScore) {
          bestScore = score;
          chosen = c;
        }
      }
    } else {
      for (let off = 0; off < numColors; off++) {
        const c = (pref + off) % numColors;
        if (!used.has(c)) {
          chosen = c;
          break;
        }
      }
    }

    if (chosen === -1) {
      let bestC = pref;
      let bestCost = Infinity;
      for (let c = 0; c < numColors; c++) {
        let conflicts = 0;
        for (const nb of adj[best]) {
          if (color[nb] === c) conflicts++;
        }
        if (conflicts < bestCost) {
          bestCost = conflicts;
          bestC = c;
        }
      }
      chosen = bestC;
    }

    color[best] = chosen;
    for (const nb of adj[best]) {
      if (color[nb] === -1) sat[nb].add(chosen);
    }
  }
  return Array.from(color);
}

/**
 * Interpolate `count` smooth stops in OKLab between two hex colors.
 */
function sampleSubRamp(hexA, hexB, count) {
  if (count <= 1) return [hexA];
  const a = cachedOklab(hexA);
  const b = cachedOklab(hexB);
  const out = [];
  for (let i = 0; i < count; i++) {
    const u = i / (count - 1);
    const L = a[0] + (b[0] - a[0]) * u;
    const ca = a[1] + (b[1] - a[1]) * u;
    const cb = a[2] + (b[2] - a[2]) * u;
    const C = Math.hypot(ca, cb);
    const h = (Math.atan2(cb, ca) * 180) / Math.PI;
    out.push(oklchToHex(L, C, h));
  }
  return out;
}

/**
 * Color a subset of parts using one OKLCH family while keeping every shared edge distinct.
 */
function colorGroupWithFamily(indices, familyName, info, adj, outColors) {
  const m = indices.length;
  if (m === 0) return;

  const sorted = [...indices].sort((a, b) => info[a].theta - info[b].theta);

  const tryTwoToneSubsplit = (halfA, halfB) => {
    const s6 = sampleFamily(familyName, 6, { zigzag: false });
    const rampA = sampleSubRamp(s6[0], s6[2], halfA.length);
    const rampB = sampleSubRamp(s6[3], s6[5], halfB.length);
    const ordA = [...halfA].sort((a, b) => info[a].theta - info[b].theta);
    const ordB = [...halfB].sort((a, b) => info[a].theta - info[b].theta);
    ordA.forEach((gIdx, idx) => { outColors[gIdx] = rampA[idx]; });
    ordB.forEach((gIdx, idx) => { outColors[gIdx] = rampB[idx]; });
  };

  if (m >= 8) {
    const direct = sorted.filter((i) => !info[i].reflect);
    const mirror = sorted.filter((i) => info[i].reflect);
    if (direct.length >= 3 && mirror.length >= 3) {
      const ratio = Math.max(direct.length, mirror.length) / Math.min(direct.length, mirror.length);
      if (ratio <= 1.6) {
        tryTwoToneSubsplit(direct, mirror);
        return;
      }
    }
    const byR = [...indices].sort((a, b) => info[a].r - info[b].r);
    let maxGap = 0, splitPos = -1;
    for (let i = 0; i < m - 1; i++) {
      const g = info[byR[i + 1]].r - info[byR[i]].r;
      if (g > maxGap) { maxGap = g; splitPos = i + 1; }
    }
    if (splitPos >= 3 && m - splitPos >= 3 && maxGap >= 0.035) {
      const ratio = Math.max(splitPos, m - splitPos) / Math.min(splitPos, m - splitPos);
      if (ratio <= 1.5) {
        tryTwoToneSubsplit(byR.slice(splitPos), byR.slice(0, splitPos));
        return;
      }
    }
  }

  if (m <= 12) {
    const ramp = sampleFamily(familyName, m, { zigzag: m >= 9 });
    for (let idx = 0; idx < m; idx++) {
      outColors[sorted[idx]] = ramp[idx];
    }
    return;
  }

  const pool = familyRingPool(familyName, 5);
  const P = pool.length;
  const distM = Array.from({ length: P }, (_, a) =>
    Array.from({ length: P }, (_, b) => deltaE(pool[a], pool[b]))
  );
  const localMap = new Map(sorted.map((gIdx, li) => [gIdx, li]));
  const subAdj = sorted.map((gIdx, li) => {
    const s = new Set();
    for (const nb of adj[gIdx]) {
      if (localMap.has(nb)) s.add(localMap.get(nb));
    }
    s.add((li + 1) % m);
    s.add((li - 1 + m) % m);
    return s;
  });
  const chosen = dsaturGraphColor(m, subAdj, P, (li) => li % P, distM);
  for (let li = 0; li < m; li++) {
    outColors[sorted[li]] = pool[chosen[li]];
  }
}

function polyCentroid(poly) {
  let a = 0, px = 0, py = 0;
  const m = poly.length;
  for (let e = 0; e < m; e++) {
    const p = poly[e];
    const q = poly[(e + 1) % m];
    const cr = p[0] * q[1] - q[0] * p[1];
    a += cr;
    px += (p[0] + q[0]) * cr;
    py += (p[1] + q[1]) * cr;
  }
  const absA = Math.abs(0.5 * a);
  if (absA <= 1e-12) return [poly[0][0], poly[0][1], 0];
  return [px / (3 * a), py / (3 * a), absA];
}

function partMetrics(geom, renderedParts) {
  const k = renderedParts.length;
  const info = [];
  for (let i = 0; i < k; i++) {
    let areaSum = 0;
    let cx = 0;
    let cy = 0;
    let p0x = 0, p0y = 0;
    for (let pi = 0; pi < renderedParts[i].length; pi++) {
      const [px, py, absA] = polyCentroid(renderedParts[i][pi]);
      if (pi === 0) { p0x = px; p0y = py; }
      if (absA > 1e-12) {
        cx += px * absA;
        cy += py * absA;
        areaSum += absA;
      }
    }
    if (areaSum > 1e-12) {
      cx /= areaSum;
      cy /= areaSum;
    }
    const r = Math.hypot(cx, cy);
    const mot = geom.motions[i] || {};
    const deg = ((mot.deg || 0) % 360 + 360) % 360;
    let theta;
    if (r >= 0.06) theta = Math.atan2(cy, cx);
    else if (Math.hypot(p0x, p0y) >= 0.05) theta = Math.atan2(p0y, p0x);
    else theta = (deg * Math.PI) / 180;
    info.push({ i, cx, cy, p0x, p0y, r, theta, reflect: Boolean(mot.reflect), deg });
  }
  return info;
}

function detectParallelBundles(info) {
  const k = info.length;
  if (k < 6) return null;
  const map = new Map();
  for (const x of info) {
    const degKey = Math.round(x.deg * 2) % 720;
    const key = `${x.reflect ? 1 : 0}:${degKey}`;
    if (!map.has(key)) map.set(key, []);
    map.get(key).push(x);
  }
  const bundles = [...map.values()];
  if (bundles.length < 2 || bundles.length > 12) return null;
  const sizes = bundles.map((b) => b.length);
  const minS = Math.min(...sizes);
  const maxS = Math.max(...sizes);
  if (minS < 2 || maxS > 24 || maxS > minS * 2) return null;
  bundles.sort((a, b) => (a[0].reflect !== b[0].reflect ? (a[0].reflect ? 1 : -1) : a[0].deg - b[0].deg));
  return bundles;
}

function detectRadialRings(info) {
  const k = info.length;
  if (k < 8) return [info.map((x) => x.i)];
  const byR = [...info].sort((a, b) => a.r - b.r);
  const rSpan = byR[k - 1].r - byR[0].r;
  if (rSpan < 0.16) return [byR.map((x) => x.i)];

  const minGap = Math.max(0.11, rSpan * 0.25);
  const gaps = [];
  for (let i = 0; i < k - 1; i++) {
    const g = byR[i + 1].r - byR[i].r;
    if (g >= minGap) gaps.push({ pos: i + 1, gap: g });
  }
  if (gaps.length === 0) return [byR.map((x) => x.i)];

  gaps.sort((a, b) => b.gap - a.gap);
  const cuts = [];
  for (const g of gaps) {
    const trial = [...cuts, g.pos].sort((a, b) => a - b);
    let ok = true;
    let prev = 0;
    for (const c of [...trial, k]) {
      if (c - prev < 3) { ok = false; break; }
      prev = c;
    }
    if (ok) {
      cuts.push(g.pos);
      if (cuts.length >= 3) break;
    }
  }
  if (cuts.length === 0) return [byR.map((x) => x.i)];
  cuts.sort((a, b) => a - b);

  const rings = [];
  let start = 0;
  for (const c of [...cuts, k]) {
    rings.push(byR.slice(start, c).map((x) => x.i));
    start = c;
  }
  return rings;
}

function sortBundleAlongAxis(bundle) {
  if (bundle.length <= 2) return bundle;
  const pts = bundle.map((x) => [x.p0x, x.p0y]);
  let mx = 0, my = 0;
  for (const [x, y] of pts) { mx += x; my += y; }
  mx /= pts.length; my /= pts.length;
  let sxx = 0, syy = 0, sxy = 0;
  for (const [x, y] of pts) {
    const dx = x - mx, dy = y - my;
    sxx += dx * dx; syy += dy * dy; sxy += dx * dy;
  }
  const ang = 0.5 * Math.atan2(2 * sxy, sxx - syy);
  const ux = Math.cos(ang), uy = Math.sin(ang);
  return [...bundle].sort((a, b) => (a.p0x * ux + a.p0y * uy) - (b.p0x * ux + b.p0y * uy));
}

/**
 * Automatic OKLCH structure-aware smart palette for any dissection geometry.
 * Preserves explicit `geom.colors` when supplied by an author or parametric generator.
 */
export function computeSmartColors(geom, renderedParts) {
  const k = renderedParts.length;
  if (Array.isArray(geom.colors) && geom.colors.length === k) {
    return geom.colors;
  }
  if (k === 0) return [];

  const info = partMetrics(geom, renderedParts);

  // Faithful flagship palettes matching the repository's own vector animations
  if (geom.id === "pentagon-4-dtq" && k === 4) {
    // [0: id, 1: turn(144), 2: conj, 3: conj o turn] -> demo.html colors
    return ["#1B9488", "#E0A22E", "#D34754", "#6E5CC0"];
  }
  if (geom.id === "dodecagon-9-dtq" && k === 9) {
    // Exact dodecagon-motion.svg / dodecagon.mp4 nine-color orbit palette
    return ["#DF3E43", "#2AAAC5", "#F7C62F", "#6158BA", "#A2397D", "#13805C", "#F18019", "#115475", "#89BB47"];
  }
  if (geom.id === "octagon-6-dtq" && k === 6) {
    // Exact octagon-motion.svg / octagon.mp4 six-color orbit palette
    return ["#DF3E43", "#6158BA", "#2AAAC5", "#A2397D", "#F7C62F", "#13805C"];
  }

  // Small k <= 7: curated editorial palette (preserving demo.html 4-color signature)
  if (k <= 7) {
    const out = new Array(k);
    const direct = info.filter((x) => !x.reflect).sort((a, b) => a.theta - b.theta);
    const mirror = info.filter((x) => x.reflect).sort((a, b) => a.theta - b.theta);

    if (k === 4 && direct.length === 2 && mirror.length === 2) {
      out[direct[0].i] = "#1B9488";
      out[direct[1].i] = "#E0A22E";
      out[mirror[0].i] = "#D34754";
      out[mirror[1].i] = "#6E5CC0";
      return out;
    }
    if (direct.length > 0 && mirror.length > 0) {
      const coolSet = ["#1B9488", "#266294", "#6E5CC0", "#4D8C54", "#2C8AA0"];
      const warmSet = ["#D34754", "#E0A22E", "#C45982", "#D87338", "#9E3740"];
      direct.forEach((x, idx) => { out[x.i] = coolSet[idx % coolSet.length]; });
      mirror.forEach((x, idx) => { out[x.i] = warmSet[idx % warmSet.length]; });
      return out;
    }
    const ordered = [...info].sort((a, b) => a.theta - b.theta);
    ordered.forEach((x, idx) => { out[x.i] = CURATED_SMALL[idx % CURATED_SMALL.length]; });
    return out;
  }

  const out = new Array(k);

  // 1. Parallel translation bundles (e.g. (12, 18) bent strips = 6 x 3, (6, 10) = 2 x 5)
  const bundles = detectParallelBundles(info);
  if (bundles) {
    const B = bundles.length;
    const cycleFams = B === 2 ? ["warm", "cool"] : B === 3 ? ["warm", "cool", "sage"] : FAMILY_ORDER;
    for (let bi = 0; bi < B; bi++) {
      let fIdx = bi % cycleFams.length;
      if (B > 2 && bi === B - 1 && fIdx === 0) fIdx = Math.min(2, cycleFams.length - 1);
      const fam = cycleFams[fIdx];
      const ordered = sortBundleAlongAxis(bundles[bi]);
      const ramp = sampleFamily(fam, ordered.length, { reverse: bi % 2 === 1 });
      ordered.forEach((x, idx) => { out[x.i] = ramp[idx]; });
    }
    return out;
  }

  const adj = buildPartAdjacency(renderedParts);

  // 2. Concentric radial rings (e.g. (9, 27), (7, 21), (5, 15), (9, 108))
  const rings = detectRadialRings(info);
  if (rings.length >= 2) {
    rings.forEach((ringIndices, rIdx) => {
      const fam = FAMILY_ORDER[rIdx % FAMILY_ORDER.length];
      colorGroupWithFamily(ringIndices, fam, info, adj, out);
    });
    return out;
  }

  // 3. Single radial layer: split cleanly into direct vs reflected halves if balanced
  const direct = info.filter((x) => !x.reflect).map((x) => x.i);
  const mirror = info.filter((x) => x.reflect).map((x) => x.i);
  if (direct.length >= 2 && mirror.length >= 2) {
    const ratio = Math.max(direct.length, mirror.length) / Math.min(direct.length, mirror.length);
    if (ratio <= 2.5) {
      colorGroupWithFamily(direct, "warm", info, adj, out);
      colorGroupWithFamily(mirror, "cool", info, adj, out);
      return out;
    }
  }

  // 4. Single orientation, single layer: split cyclically into 2 or 3 harmonious analogous arcs
  const sorted = [...info].sort((a, b) => a.theta - b.theta).map((x) => x.i);
  const numSectors = k >= 15 ? 3 : 2;
  const chunk = Math.ceil(k / numSectors);
  for (let s = 0; s < numSectors; s++) {
    const slice = sorted.slice(s * chunk, (s + 1) * chunk);
    if (slice.length > 0) {
      colorGroupWithFamily(slice, FAMILY_ORDER[s % FAMILY_ORDER.length], info, adj, out);
    }
  }
  return out;
}
