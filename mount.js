// OnDento: 구강스캔을 교합기에 올릴 자리를 휴대폰에서 찾는다. 컴퓨터 프로그램의 meshcad/mounting.py(locate, arch, tooth_area, _best, _agree, _odd, guess_jaws)를 그대로 옮긴 것이다. 치아 번호를 읽어 올리는 것만 빠져 있다.
// 틀(M)은 4x4 행 우선 배열이다. 원점 앞니 끝의 정중선, Y 뒤쪽, Z 교합면이 향하는 쪽(상악 기준 아래).
// 점들은 [x0, y0, z0, x1, ...] 모양의 Float64Array로 다룬다. 계산만 있고 화면과는 무관하다.
'use strict';
const Mount = (() => {
  class MountError extends Error {}
  const UPPER = /upper|maxil|상악|(?<![a-z])(ub|uj|max)(?![a-z])/i, LOWER = /lower|mandib|하악|(?<![a-z])(lb|lj|mand)(?![a-z])/i;

  // ------------------------------------------------------------ 작은 도구
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]], sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const mul = (a, k) => [a[0] * k, a[1] * k, a[2] * k], norm = a => Math.hypot(a[0], a[1], a[2]);
  const unit = v => mul(v, 1 / Math.max(norm(v), 1e-12));
  const pt = (V, i) => [V[3 * i], V[3 * i + 1], V[3 * i + 2]];
  const count = V => V.length / 3;
  function basis(d) { const x = unit(cross(d, Math.abs(d[2]) < .9 ? [0, 0, 1] : [0, 1, 0])); return [x, cross(d, x)]; }
  function every(V, step) { step = Math.max(1, step); const n = Math.ceil(count(V) / step), o = new Float64Array(n * 3);
    for (let i = 0, j = 0; i < count(V); i += step, j++) { o[3 * j] = V[3 * i]; o[3 * j + 1] = V[3 * i + 1]; o[3 * j + 2] = V[3 * i + 2]; } return o; }
  function pick(V, idx) { const o = new Float64Array(idx.length * 3); idx.forEach((i, j) => { o[3 * j] = V[3 * i]; o[3 * j + 1] = V[3 * i + 1]; o[3 * j + 2] = V[3 * i + 2]; }); return o; }
  function mean(V) { const c = [0, 0, 0], n = count(V); for (let i = 0; i < n; i++) { c[0] += V[3 * i]; c[1] += V[3 * i + 1]; c[2] += V[3 * i + 2]; } return mul(c, 1 / Math.max(n, 1)); }
  function along(V, d) { const n = count(V), o = new Float64Array(n); for (let i = 0; i < n; i++) o[i] = V[3 * i] * d[0] + V[3 * i + 1] * d[1] + V[3 * i + 2] * d[2]; return o; }
  function percentile(a, q) { const s = Float64Array.from(a).sort(), k = (s.length - 1) * q / 100, i = Math.floor(k);
    return i + 1 < s.length ? s[i] + (s[i + 1] - s[i]) * (k - i) : s[i]; }
  const ptp = a => { let lo = Infinity, hi = -Infinity; for (const x of a) { if (x < lo) lo = x; if (x > hi) hi = x; } return hi - lo; };
  const amin = a => { let m = Infinity; for (const x of a) if (x < m) m = x; return m; }, amax = a => { let m = -Infinity; for (const x of a) if (x > m) m = x; return m; };
  function smallestAxis(V) {           // 점들이 가장 덜 퍼진 방향(SVD의 마지막 오른쪽 특이벡터). V는 이미 가운데를 뺀 점
    const C = [[0, 0, 0], [0, 0, 0], [0, 0, 0]], n = count(V);
    for (let i = 0; i < n; i++) { const p = pt(V, i); for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) C[a][b] += p[a] * p[b]; }
    const E = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];                // 야코비 회전으로 고윳값 분해
    for (let sweep = 0; sweep < 60; sweep++) {
      let off = Math.abs(C[0][1]) + Math.abs(C[0][2]) + Math.abs(C[1][2]); if (off < 1e-14 * (Math.abs(C[0][0]) + Math.abs(C[1][1]) + Math.abs(C[2][2]) + 1e-300)) break;
      for (const [p, q] of [[0, 1], [0, 2], [1, 2]]) {
        if (Math.abs(C[p][q]) < 1e-300) continue;
        const th = (C[q][q] - C[p][p]) / (2 * C[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
        for (let k = 0; k < 3; k++) { const a = C[k][p], b = C[k][q]; C[k][p] = c * a - s * b; C[k][q] = s * a + c * b; }
        for (let k = 0; k < 3; k++) { const a = C[p][k], b = C[q][k]; C[p][k] = c * a - s * b; C[q][k] = s * a + c * b; }
        for (let k = 0; k < 3; k++) { const a = E[k][p], b = E[k][q]; E[k][p] = c * a - s * b; E[k][q] = s * a + c * b; }
      }
    }
    const i = [0, 1, 2].reduce((m, k) => C[k][k] < C[m][m] ? k : m, 0); return unit([E[0][i], E[1][i], E[2][i]]);
  }
  const ck = (x, y, z) => (x + 20000) + (y + 20000) * 40000 + (z + 20000) * 1.6e9;   // 칸 번호 -> 하나의 수
  function uniqueCells(keys, dims) {   // np.unique(floor(...), axis=0, return_index=True)의 첫 자리들(칸 순서대로)
    const n = keys.length / dims, first = new Map();
    for (let i = 0; i < n; i++) { const o = i * dims, k = ck(keys[o], keys[o + 1], dims === 3 ? keys[o + 2] : 0); if (!first.has(k)) first.set(k, i); }
    const cmp = (a, b) => { for (let d = 0; d < dims; d++) { const x = keys[a * dims + d] - keys[b * dims + d]; if (x) return x; } return 0; };
    return [...first.values()].sort(cmp);
  }
  // 격자로 나눈 가까운 점 찾기. nearest는 cap(mm)까지 찾는다(그보다 멀면 cap. 쓰는 곳에서 그 차이는 무시할 만하다)
  class Grid {
    constructor(P, dims, cell) { this.P = P; this.D = dims; this.c = cell; this.m = new Map(); const n = P.length / dims;
      for (let i = 0; i < n; i++) { const o = i * dims, k = ck(Math.floor(P[o] / cell), Math.floor(P[o + 1] / cell), dims === 3 ? Math.floor(P[o + 2] / cell) : 0);
        let a = this.m.get(k); if (!a) this.m.set(k, a = []); a.push(i); } }
    any(q, r) {
      const c = this.c, D = this.D, P = this.P, R = Math.ceil(r / c), r2 = r * r, x0 = Math.floor(q[0] / c), y0 = Math.floor(q[1] / c), z0 = D === 3 ? Math.floor(q[2] / c) : 0, Rz = D === 3 ? R : 0;
      for (let dx = -R; dx <= R; dx++) for (let dy = -R; dy <= R; dy++) for (let dz = -Rz; dz <= Rz; dz++) {
        const a = this.m.get(ck(x0 + dx, y0 + dy, z0 + dz)); if (!a) continue;
        for (const i of a) { const o = i * D, ex = P[o] - q[0], ey = P[o + 1] - q[1], ez = D === 3 ? P[o + 2] - q[2] : 0; if (ex * ex + ey * ey + ez * ez <= r2) return true; } }
      return false;
    }
    nearest(q, cap = 12) {             // 3차원 전용
      const c = this.c, P = this.P, x0 = Math.floor(q[0] / c), y0 = Math.floor(q[1] / c), z0 = Math.floor(q[2] / c), RM = Math.ceil(cap / c); let best = cap * cap;
      for (let R = 0; R <= RM; R++) {
        if (R > 0 && (R - 1) * c >= Math.sqrt(best)) break;
        for (let dx = -R; dx <= R; dx++) for (let dy = -R; dy <= R; dy++) {
          const edge = Math.abs(dx) === R || Math.abs(dy) === R;
          for (let dz = -R; dz <= R; dz += edge ? 1 : 2 * R || 1) {
            const a = this.m.get(ck(x0 + dx, y0 + dy, z0 + dz)); if (!a) continue;
            for (const i of a) { const o = 3 * i, ex = P[o] - q[0], ey = P[o + 1] - q[1], ez = P[o + 2] - q[2], e = ex * ex + ey * ey + ez * ez; if (e < best) best = e; } } }
      }
      return Math.sqrt(best);
    }
  }
  class Dense {                        // 3차원 점까지의 가장 가까운 거리(cap까지). 칸을 배열로 두어 Map을 쓰는 Grid보다 훨씬 빠르다
    constructor(P, c) { const n = count(P), lo = [Infinity, Infinity, Infinity], hi = [-Infinity, -Infinity, -Infinity]; this.P = P; this.c = c;
      for (let i = 0; i < n; i++) for (let k = 0; k < 3; k++) { const v = Math.floor(P[3 * i + k] / c); if (v < lo[k]) lo[k] = v; if (v > hi[k]) hi[k] = v; }
      if (!n) { lo.fill(0); hi.fill(0); }
      this.o = lo; const [nx, ny, nz] = this.n = [hi[0] - lo[0] + 1, hi[1] - lo[1] + 1, hi[2] - lo[2] + 1], at = new Int32Array(n), s = this.s = new Int32Array(nx * ny * nz + 1);
      for (let i = 0; i < n; i++) { at[i] = ((Math.floor(P[3 * i] / c) - lo[0]) * ny + Math.floor(P[3 * i + 1] / c) - lo[1]) * nz + Math.floor(P[3 * i + 2] / c) - lo[2]; s[at[i] + 1]++; }
      for (let k = 0; k < s.length - 1; k++) s[k + 1] += s[k];
      const fill = s.slice(0, -1), I = this.i = new Int32Array(n); for (let i = 0; i < n; i++) I[fill[at[i]]++] = i; }
    nearest(q, cap = 12) {
      const c = this.c, P = this.P, s = this.s, I = this.i, [nx, ny, nz] = this.n, x0 = Math.floor(q[0] / c) - this.o[0], y0 = Math.floor(q[1] / c) - this.o[1], z0 = Math.floor(q[2] / c) - this.o[2], RM = Math.ceil(cap / c);
      let best = cap * cap;
      const scan = k => { for (let a = s[k]; a < s[k + 1]; a++) { const o = 3 * I[a], ex = P[o] - q[0], ey = P[o + 1] - q[1], ez = P[o + 2] - q[2], e = ex * ex + ey * ey + ez * ez; if (e < best) best = e; } };
      for (let R = 0; R <= RM; R++) {
        if (R > 0 && (R - 1) * c >= Math.sqrt(best)) break;
        const xb = Math.min(nx - 1, x0 + R), yb = Math.min(ny - 1, y0 + R), za = Math.max(0, z0 - R), zb = Math.min(nz - 1, z0 + R);
        for (let x = Math.max(0, x0 - R); x <= xb; x++) for (let y = Math.max(0, y0 - R); y <= yb; y++) { const k = (x * ny + y) * nz;
          if (Math.abs(x - x0) === R || Math.abs(y - y0) === R) for (let z = za; z <= zb; z++) scan(k + z);
          else { if (z0 - R >= 0 && z0 - R < nz) scan(k + z0 - R); if (R && z0 + R >= 0 && z0 + R < nz) scan(k + z0 + R); } } }
      return Math.sqrt(best); }
  }
  function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6D2B79F5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

  // ------------------------------------------------------------ 볼록 껍질(평평한 판이 얹히는 면을 찾는 데만 쓴다)
  function hull(P) {
    const n = count(P); if (n < 4) return null; const p = i => pt(P, i);
    let ext = 0; for (let i = 0; i < n; i++) ext = Math.max(ext, Math.abs(P[3 * i]), Math.abs(P[3 * i + 1]), Math.abs(P[3 * i + 2])); const eps = 1e-9 * Math.max(ext, 1);
    let i0 = 0; for (let i = 1; i < n; i++) if (P[3 * i] < P[3 * i0]) i0 = i;
    let i1 = -1, b = -1; for (let i = 0; i < n; i++) { const d = norm(sub(p(i), p(i0))); if (d > b) { b = d; i1 = i; } }
    let i2 = -1; b = -1; const e01 = unit(sub(p(i1), p(i0)));
    for (let i = 0; i < n; i++) { const w = sub(p(i), p(i0)), d = norm(cross(w, e01)); if (d > b) { b = d; i2 = i; } }
    let i3 = -1; b = -1; const nn = unit(cross(sub(p(i1), p(i0)), sub(p(i2), p(i0))));
    for (let i = 0; i < n; i++) { const d = Math.abs(dot(sub(p(i), p(i0)), nn)); if (d > b) { b = d; i3 = i; } }
    if (b < 1e3 * eps) return null;
    const inner = mul(add(add(p(i0), p(i1)), add(p(i2), p(i3))), .25);
    const face = (a, bb, c) => { const nv = cross(sub(p(bb), p(a)), sub(p(c), p(a))), l = norm(nv); if (l < 1e-300) return null;
      let f = { v: [a, bb, c], n: mul(nv, 1 / l), area: l / 2 }; f.off = dot(f.n, p(a)); if (dot(f.n, inner) - f.off > 0) { f = { v: [a, c, bb], n: mul(f.n, -1), area: f.area }; f.off = dot(f.n, p(a)); } return f; };
    let F = [face(i0, i1, i2), face(i0, i1, i3), face(i0, i2, i3), face(i1, i2, i3)];
    if (F.some(f => !f)) return null;
    const used = new Set([i0, i1, i2, i3]);
    for (let i = 0; i < n; i++) {
      if (used.has(i)) continue; const q = p(i), vis = [], keep = [];
      for (const f of F) (dot(f.n, q) - f.off > eps ? vis : keep).push(f);
      if (!vis.length) continue;
      const edges = new Set(); for (const f of vis) for (let k = 0; k < 3; k++) edges.add(f.v[k] + ',' + f.v[(k + 1) % 3]);
      const add2 = [];
      for (const f of vis) for (let k = 0; k < 3; k++) { const a = f.v[k], c = f.v[(k + 1) % 3]; if (!edges.has(c + ',' + a)) {
        const nv = cross(sub(p(c), p(a)), sub(q, p(a))), l = norm(nv); if (l < 1e-300) continue; const g = { v: [a, c, i], n: mul(nv, 1 / l), area: l / 2 }; g.off = dot(g.n, p(a)); add2.push(g); } }
      F = keep.concat(add2);
    }
    return F;
  }

  // ------------------------------------------------------------ mounting.py 그대로
  function facing(V, F) {
    const s = [0, 0, 0]; let a = 0;
    for (let k = 0; k < F.length; k += 3) { const p0 = pt(V, F[k]), n = cross(sub(pt(V, F[k + 1]), p0), sub(pt(V, F[k + 2]), p0)); s[0] += n[0]; s[1] += n[1]; s[2] += n[2]; a += norm(n); }
    return norm(s) > .12 * a ? unit(s) : null;
  }
  function near(A, B, r = 1.2, n = 40000) {
    const a = every(A, Math.floor(count(A) / n)), b = every(B, Math.floor(count(B) / (3 * n))), g = new Grid(b, 3, r), out = [];
    for (let i = 0; i < count(a); i++) if (g.any(pt(a, i), r)) out.push(a[3 * i], a[3 * i + 1], a[3 * i + 2]);
    return Float64Array.from(out);
  }
  function rest(V, d) {
    for (let it = 0; it < 6; it++) {
      const [x, y] = basis(d), h = along(V, d), u = along(V, x), v = along(V, y), n = h.length, umin = amin(u), vmin = amin(v);
      const I = new Int32Array(n), J = new Int32Array(n); let jmax = 0;
      for (let k = 0; k < n; k++) { I[k] = Math.floor((u[k] - umin) / 2); J[k] = Math.floor((v[k] - vmin) / 2); if (J[k] > jmax) jmax = J[k]; }
      const top = new Map(); for (let k = 0; k < n; k++) { const key = I[k] * (jmax + 1) + J[k], o = top.get(key); if (o === undefined || h[k] > h[o]) top.set(key, k); }
      const P = pick(V, [...top.values()]), H = hull(P);
      if (!H) return d;
      let big = null, bw = 0; const w = H.map(f => dot(f.n, d) > .9 ? f.area : 0);
      H.forEach((f, k) => { if (w[k] > bw) { bw = w[k]; big = f.n; } });
      if (!big) return d;
      let s = [0, 0, 0]; H.forEach((f, k) => { if (dot(f.n, big) > .995) s = add(s, mul(f.n, w[k])); });
      const nw = unit(s); if (dot(nw, d) > .99999) return nw; d = nw;
    }
    return d;
  }
  function solve3(A, b) {              // 3x3 연립방정식
    const M = A.map((r, i) => [...r, b[i]]);
    for (let c = 0; c < 3; c++) { let p = c; for (let r = c + 1; r < 3; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r; [M[c], M[p]] = [M[p], M[c]];
      if (Math.abs(M[c][c]) < 1e-300) return [0, 0, 0];
      for (let r = 0; r < 3; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k < 4; k++) M[r][k] -= f * M[c][k]; } }
    return [M[0][3] / M[0][0], M[1][3] / M[1][1], M[2][3] / M[2][2]];
  }
  function parabola(p) {               // p: [x0, y0, x1, y1, ...]
    const n = p.length / 2;
    const fit = t => {
      const ca = Math.cos(t), sa = Math.sin(t), u = new Float64Array(n), v = new Float64Array(n), w = new Float64Array(n).fill(1), e = new Float64Array(n);
      for (let i = 0; i < n; i++) { u[i] = p[2 * i] * sa - p[2 * i + 1] * ca; v[i] = p[2 * i] * ca + p[2 * i + 1] * sa; }
      let c = [0, 0, 0];
      for (let it = 0; it < 4; it++) {
        const A = [[0, 0, 0], [0, 0, 0], [0, 0, 0]], b = [0, 0, 0];
        for (let i = 0; i < n; i++) { const r = [u[i] * u[i], u[i], 1], ww = w[i] * w[i]; for (let a = 0; a < 3; a++) { b[a] += r[a] * v[i] * ww; for (let k = 0; k < 3; k++) A[a][k] += r[a] * r[k] * ww; } }
        c = solve3(A, b);
        for (let i = 0; i < n; i++) { const s = Math.sqrt(1 + (2 * c[0] * u[i] + c[1]) ** 2); e[i] = (c[0] * u[i] * u[i] + c[1] * u[i] + c[2] - v[i]) / s; w[i] = 1 / s / Math.sqrt(1 + (e[i] / 2) ** 2); }
      }
      if (c[0] >= -.004) return [Infinity, 0];
      let m = 0; for (let i = 0; i < n; i++) m += Math.min(Math.abs(e[i]), 6); return [m / n, -c[1] / (2 * c[0])];
    };
    const R = x => x * Math.PI / 180;
    let t = 0, best = Infinity; for (let a = 0; a < 360; a += 6) { const f = fit(R(a))[0]; if (f < best) { best = f; t = R(a); } }
    for (const s of [2, .5]) { let tt = t, bb = Infinity; for (let k = -4; k <= 4; k++) { const x = t + R(k * s), f = fit(x)[0]; if (f < bb) { bb = f; tt = x; } } t = tt; }
    const [e, x0] = fit(t); return [t, x0, e];
  }
  function nelderMead(f, x0, simplex, xatol = .01, fatol = 1e-5) {   // scipy.optimize.minimize(method='Nelder-Mead')와 같은 규칙
    const N = 2, maxit = 200 * N; let sim = simplex.map(s => s.slice()), fs = sim.map(f), it = 1, calls = 3;
    const ord = () => { const o = [0, 1, 2].sort((a, b) => fs[a] - fs[b]); sim = o.map(i => sim[i]); fs = o.map(i => fs[i]); };
    ord();
    while (calls < maxit && it < maxit) {
      let mx = 0, mf = 0; for (let k = 1; k <= N; k++) { mx = Math.max(mx, Math.abs(sim[k][0] - sim[0][0]), Math.abs(sim[k][1] - sim[0][1])); mf = Math.max(mf, Math.abs(fs[0] - fs[k])); }
      if (mx <= xatol && mf <= fatol) break;
      const xb = [(sim[0][0] + sim[1][0]) / 2, (sim[0][1] + sim[1][1]) / 2], w = sim[N];
      const xr = [2 * xb[0] - w[0], 2 * xb[1] - w[1]], fr = f(xr); calls++; let shrink = false;
      if (fr < fs[0]) { const xe = [3 * xb[0] - 2 * w[0], 3 * xb[1] - 2 * w[1]], fe = f(xe); calls++; if (fe < fr) { sim[N] = xe; fs[N] = fe; } else { sim[N] = xr; fs[N] = fr; } }
      else if (fr < fs[N - 1]) { sim[N] = xr; fs[N] = fr; }
      else if (fr < fs[N]) { const xc = [1.5 * xb[0] - .5 * w[0], 1.5 * xb[1] - .5 * w[1]], fc = f(xc); calls++; if (fc <= fr) { sim[N] = xc; fs[N] = fc; } else shrink = true; }
      else { const xc = [.5 * xb[0] + .5 * w[0], .5 * xb[1] + .5 * w[1]], fc = f(xc); calls++; if (fc < fs[N]) { sim[N] = xc; fs[N] = fc; } else shrink = true; }
      if (shrink) for (let k = 1; k <= N; k++) { sim[k] = [sim[0][0] + .5 * (sim[k][0] - sim[0][0]), sim[0][1] + .5 * (sim[k][1] - sim[0][1])]; fs[k] = f(sim[k]); calls++; }
      ord(); it++;
    }
    return { x: sim[0], fun: fs[0] };
  }
  function midline(q, h, t, x0, wide = true) {   // q: [u0, v0, ...], h: 높이
    const n = h.length, P0 = new Float64Array(n * 3), K = new Float64Array(n * 3);
    for (let i = 0; i < n; i++) { P0[3 * i] = q[2 * i]; P0[3 * i + 1] = q[2 * i + 1]; P0[3 * i + 2] = h[i]; for (let k = 0; k < 3; k++) K[3 * i + k] = Math.floor(P0[3 * i + k] / 1.2); }
    const P = pick(P0, uniqueCells(K, 3)), np_ = count(P), tree = new Dense(P, 2.4);
    let mx = 0, my = 0; for (let i = 0; i < np_; i++) { mx += P[3 * i]; my += P[3 * i + 1]; } const m = [mx / np_, my / np_];
    const S = every(P, Math.floor(np_ / 2500)), ns = count(S);
    const r0 = [Math.sin(t), -Math.cos(t)], mr = m[0] * r0[0] + m[1] * r0[1], o0 = [r0[0] * x0 + m[0] - r0[0] * mr, r0[1] * x0 + m[1] - r0[1] * mr];
    const cost = z => { const a = t + z[0] / 25, r = [Math.sin(a), -Math.cos(a)]; let s = 0;
      for (let i = 0; i < ns; i++) { const k = (S[3 * i] - o0[0]) * r[0] + (S[3 * i + 1] - o0[1]) * r[1] - z[1];
        const e = tree.nearest([S[3 * i] - 2 * k * r[0], S[3 * i + 1] - 2 * k * r[1], S[3 * i + 2]]); s += e * e / (e * e + 2.25); }
      return s / ns; };
    let g = [];
    if (wide) { for (let a = -6; a <= 6.05; a += 1.5) for (let b = -6; b <= 6.05; b += 1.5) g.push([cost([a, b]), a, b]); }
    else g = [[0, 0, 0]];
    g.sort((A, B) => A[0] - B[0] || A[1] - B[1] || A[2] - B[2]);
    const runs = g.slice(0, 2).map(z => nelderMead(cost, [z[1], z[2]], [[z[1], z[2]], [z[1] + .8, z[2]], [z[1], z[2] + .8]]));
    const best = runs.reduce((A, B) => B.fun < A.fun ? B : A);
    const a = t + best.x[0] / 25, r = [Math.sin(a), -Math.cos(a)];
    return [a, o0[0] * r[0] + o0[1] * r[1] + best.x[1]];
  }
  function fitArch(V0, d0, useRest = true) {
    let V = every(V0, Math.floor(count(V0) / 300000)); const c = mean(V), n = count(V);
    V = V.map((x, i) => x - c[i % 3]);
    let d = useRest ? rest(V, unit(d0)) : unit(d0), notes = [], ahead = null, mid = [0, 0, 0], I, back, ey, bu, bv, front, Mres;
    for (let step = 0; step < 5; step++) {
      const [x, y] = basis(d), h = along(V, d), qx = along(V, x), qy = along(V, y);
      const top = percentile(h, 99.98);
      const bi = []; for (let i = 0; i < n; i++) if (h[i] > top - 3) bi.push(i);
      const bk = new Float64Array(bi.length * 2); bi.forEach((i, j) => { bk[2 * j] = Math.floor(qx[i]); bk[2 * j + 1] = Math.floor(qy[i]); });
      const band = []; for (const j of uniqueCells(bk, 2)) band.push(qx[bi[j]], qy[bi[j]]);
      if (band.length / 2 < 40) throw new MountError('치아가 있는 자리를 찾지 못했어요.');
      let t, x0, err;
      if (ahead === null) { [t, x0, err] = parabola(band); if (!isFinite(err) || err > 4.5) throw new MountError('치열궁 모양을 알아보지 못했어요. 한쪽만 있는 스캔이면 방향을 자동으로 정하기 어려워요.'); }
      else { t = Math.atan2(dot(ahead, y), dot(ahead, x)); x0 = dot(mid, sub(mul(x, Math.sin(t)), mul(y, Math.cos(t)))); }
      const mi = []; for (let i = 0; i < n; i++) if (h[i] > top - 9) mi.push(i);
      const mq = new Float64Array(mi.length * 2), mh = new Float64Array(mi.length); mi.forEach((i, j) => { mq[2 * j] = qx[i]; mq[2 * j + 1] = qy[i]; mh[j] = h[i]; });
      [t, x0] = midline(mq, mh, t, x0, ahead === null);
      const a2 = [Math.cos(t), Math.sin(t)], r2 = [Math.sin(t), -Math.cos(t)];
      const u = new Float64Array(n), v = new Float64Array(n); for (let i = 0; i < n; i++) { u[i] = qx[i] * r2[0] + qy[i] * r2[1] - x0; v[i] = qx[i] * a2[0] + qy[i] * a2[1]; }
      const nb = band.length / 2; bu = new Float64Array(nb); bv = new Float64Array(nb);
      for (let i = 0; i < nb; i++) { bu[i] = band[2 * i] * r2[0] + band[2 * i + 1] * r2[1] - x0; bv[i] = band[2 * i] * a2[0] + band[2 * i + 1] * a2[1]; }
      if (Math.min(-amin(bu), amax(bu)) < 14 || ptp(bv) < 18) throw new MountError('치아가 한쪽에만 있거나 너무 짧은 스캔이라 자동으로 올리기 어려워요.');
      if (ptp(bu) > 100 || ptp(bv) > 100) throw new MountError('크기가 치열궁보다 커요. 파일의 단위가 mm인지 확인해 주세요.');
      const midv = []; for (let i = 0; i < nb; i++) if (Math.abs(bu[i]) < 9) midv.push(bv[i]);
      front = midv.length > 5 ? percentile(midv, 98) : percentile(bv, 99);
      const tip = (test, rank = 20) => { const idx = []; for (let i = 0; i < n; i++) if (test(i)) idx.push(i); if (idx.length < rank) return null;
        const use = idx.length > rank ? idx.sort((a, b) => h[b] - h[a]).slice(0, rank) : idx; return mean(pick(V, use)); };
      const inc = [-1, 1].map(s => tip(i => s * u[i] > 1 && s * u[i] < 8 && v[i] > front - 7)).filter(p => p !== null && dot(p, d) > top - 4);
      back = [];
      for (const s of [-1, 1]) { let p = null;
        for (const [lo, hi] of [[24, 36], [20, 44], [14, 60]]) { p = tip(i => s * u[i] > 10 && v[i] < front - lo && v[i] > front - hi); if (p !== null && dot(p, d) > top - 4) break; p = null; }
        if (p === null) throw new MountError('양쪽 어금니 자리를 찾지 못했어요.'); back.push(p); }
      const ex = add(mul(x, r2[0]), mul(y, r2[1])); ey = add(mul(x, a2[0]), mul(y, a2[1])); ahead = ey; mid = mul(ex, x0);
      if (inc.length) I = mul(inc.reduce(add), 1 / inc.length);
      else { I = mul(add(back[0], back[1]), .5); I = add(I, mul(ey, front - dot(I, ey))); notes = ['앞니가 없어 치열궁 모양으로 앞쪽 위치를 짐작했어요.']; }
      I = add(I, mul(ex, x0 - dot(I, ex)));
      if (inc.length) { let nn = unit(cross(sub(back[0], I), sub(back[1], I))); if (dot(nn, d) < 0) nn = mul(nn, -1);
        if (dot(nn, d) < .9) break; const done = dot(nn, d) > .999999; d = nn; if (done) break; }
      else break;
    }
    const Y = unit(sub(mul(ey, -1), mul(d, dot(mul(ey, -1), d)))), X = cross(Y, d), T = add(I, c);
    Mres = [[X[0], Y[0], d[0], T[0]], [X[1], Y[1], d[1], T[1]], [X[2], Y[2], d[2], T[2]], [0, 0, 0, 1]];
    let rad = 0; for (let i = 0; i < bu.length; i++) rad += Math.hypot(bu[i], bv[i] - (front - 25));
    return { M: Mres, width: norm(sub(back[0], back[1])), radius: rad / bu.length, notes };
  }
  function cusps(V, d, size = 7) {
    const [x, y] = basis(d), h = along(V, d), qx = along(V, x), qy = along(V, y), n = h.length, ux = amin(qx), uy = amin(qy);
    const I = new Int32Array(n), J = new Int32Array(n); let W = 0, Hh = 0;
    for (let k = 0; k < n; k++) { I[k] = Math.floor((qx[k] - ux) / .8) + 4; J[k] = Math.floor((qy[k] - uy) / .8) + 4; W = Math.max(W, I[k]); Hh = Math.max(Hh, J[k]); }
    W += 5; Hh += 5; const G = new Float64Array(W * Hh).fill(-Infinity);
    for (let k = 0; k < n; k++) { const a = I[k] * Hh + J[k]; if (h[k] > G[a]) G[a] = h[k]; }
    const r = size >> 1, T = new Float64Array(W * Hh), F = new Float64Array(W * Hh);   // 7x7 가장 큰 값(가장자리는 반사)
    const refl = (i, m) => { while (i < 0 || i >= m) i = i < 0 ? -i - 1 : 2 * m - i - 1; return i; };
    for (let i = 0; i < W; i++) for (let j = 0; j < Hh; j++) { let m = -Infinity; for (let o = -r; o <= r; o++) m = Math.max(m, G[i * Hh + refl(j + o, Hh)]); T[i * Hh + j] = m; }
    for (let i = 0; i < W; i++) for (let j = 0; j < Hh; j++) { let m = -Infinity; for (let o = -r; o <= r; o++) m = Math.max(m, T[refl(i + o, W) * Hh + j]); F[i * Hh + j] = m; }
    const on = []; for (let k = 0; k < n; k++) if (h[k] >= F[I[k] * Hh + J[k]] - 1e-9) on.push(k);
    return pick(V, on);
  }
  function cuspPlane(C, d) {
    const r = rng(0), nc = count(C); let best = [0, null, null]; if (nc < 3) return best;
    for (let s = 0; s < 4000; s++) {
      const a = pt(C, Math.floor(r() * nc)), b = pt(C, Math.floor(r() * nc)), c = pt(C, Math.floor(r() * nc));
      let m = cross(sub(b, a), sub(c, a)); const l = norm(m); if (!(l > 300)) continue; m = mul(m, 1 / l); if (dot(m, d) < 0) m = mul(m, -1); if (!(dot(m, d) > .9)) continue;
      const o = dot(m, a); let k = 0; for (let i = 0; i < nc; i++) if (Math.abs(C[3 * i] * m[0] + C[3 * i + 1] * m[1] + C[3 * i + 2] * m[2] - o) < 1.2) k++;
      if (k > best[0]) best = [k, m, o];
    }
    return best;
  }
  function arch(V0, d) {
    const V = every(V0, Math.floor(count(V0) / 300000)); d = unit(d);
    const C = cusps(V, d), sets = [V], out = []; let err = null;
    const [, n, h] = cuspPlane(C, d);
    if (n) {
      const hv = along(V, n), high = []; for (let i = 0; i < hv.length; i++) if (hv[i] - h > 2.5) high.push(i);
      if (high.length) {
        const [x, y] = basis(n), qx = along(V, x), qy = along(V, y), hq = new Float64Array(high.length * 2);
        high.forEach((i, j) => { hq[2 * j] = qx[i]; hq[2 * j + 1] = qy[i]; });
        const g = new Grid(hq, 2, 5), keep = []; for (let i = 0; i < hv.length; i++) if (!g.any([qx[i], qy[i]], 5)) keep.push(i);
        sets.push(pick(V, keep));
      }
    }
    for (const W of sets) {
      if (count(W) < 1000) continue;
      try { const a = fitArch(W, n && W !== V ? n : d), z = [a.M[0][2], a.M[1][2], a.M[2][2]], o = [a.M[0][3], a.M[1][3], a.M[2][3]];
        let k = 0; for (let i = 0; i < count(C); i++) if (Math.abs(dot(sub(pt(C, i), o), z) + .6) < 1.5) k++; out.push([k, a]); }
      catch (e) { if (!(e instanceof MountError)) throw e; err = err || e; }
    }
    if (!out.length) throw err || new MountError('치아가 있는 자리를 찾지 못했어요.');
    return out.reduce((A, B) => B[0] > A[0] ? B : A)[1];
  }
  const turn = M => M.map(r => [-r[0], r[1], -r[2], r[3]]);
  // ------------------------------------------------------------ 치아 자리와 여러 방법으로 견주기 (mounting.py의 tooth_area, _agree, _odd, _best)
  function ball(g, q, r) {             // 격자 g에서 q의 r 안에 있는 점 번호들
    const c = g.c, D = g.D, P = g.P, R = Math.ceil(r / c), r2 = r * r, x0 = Math.floor(q[0] / c), y0 = Math.floor(q[1] / c), z0 = D === 3 ? Math.floor(q[2] / c) : 0, Rz = D === 3 ? R : 0, out = [];
    for (let dx = -R; dx <= R; dx++) for (let dy = -R; dy <= R; dy++) for (let dz = -Rz; dz <= Rz; dz++) {
      const a = g.m.get(ck(x0 + dx, y0 + dy, z0 + dz)); if (!a) continue;
      for (const i of a) { const o = i * D, ex = P[o] - q[0], ey = P[o + 1] - q[1], ez = D === 3 ? P[o + 2] - q[2] : 0; if (ex * ex + ey * ey + ez * ez <= r2) out.push(i); } }
    return out; }
  const areaMemo = new WeakMap();
  function toothArea(V, F, d0, reach = 6.5) {     // 점마다 치아 자리인지(Uint8Array). 알 수 없으면 null
    const d = unit(d0), key = d.map(x => x.toFixed(6)).join(); let memo = areaMemo.get(V); if (!memo) areaMemo.set(V, memo = new Map());
    if (!memo.has(key)) memo.set(key, toothArea0(V, F, d, reach)); return memo.get(key); }
  function toothArea0(V, F, d, reach) {
    const nv = count(V), W = every(V, Math.floor(nv / 300000)), [, n, h] = cuspPlane(cusps(W, d), d); if (!n) return null;
    const [x, y] = basis(n); let C = cusps(W, n, 5), idx = [];
    for (let i = 0; i < count(C); i++) if (Math.abs(dot(pt(C, i), n) - h) < 3.5) idx.push(i);
    C = pick(C, idx);
    const E = new Map(), fn = F.length;                                   // 스캔이 끊긴 가장자리는 교두가 아니다
    for (let t = 0; t < fn; t += 3) for (let k = 0; k < 3; k++) { const a = F[t + k], b = F[t + (k + 1) % 3], key = a < b ? a * nv + b : b * nv + a; E.set(key, (E.get(key) || 0) + 1); }
    const rim = new Set(); for (const [k, c] of E) if (c === 1) { rim.add(Math.floor(k / nv)); rim.add(k % nv); }
    if (rim.size && count(C)) { const g = new Grid(pick(V, [...rim]), 3, 2.5); idx = []; for (let i = 0; i < count(C); i++) if (!g.any(pt(C, i), 2.5)) idx.push(i); C = pick(C, idx); }
    if (count(C) < 8) return null;
    const nw = count(W), q = new Float64Array(nw * 2), t = along(W, n); for (let i = 0; i < nw; i++) { const p = pt(W, i); q[2 * i] = dot(p, x); q[2 * i + 1] = dot(p, y); }
    const g2 = new Grid(q, 2, 3.2); idx = [];
    for (let i = 0; i < count(C); i++) { const p = pt(C, i), c = [dot(p, x), dot(p, y)], top = dot(p, n), dif = [];      // 둥글고 완만한 잇몸은 3 mm 옆에서도 거의 낮아지지 않는다
      for (const j of ball(g2, c, 3.2)) if (Math.hypot(q[2 * j] - c[0], q[2 * j + 1] - c[1]) > 2.2) dif.push(top - t[j]);
      if (dif.length > 5 && percentile(dif, 60) > .8) idx.push(i); }
    C = pick(C, idx); if (count(C) < 8) return null;
    const g3 = new Grid(C, 3, 15); idx = []; for (let i = 0; i < count(C); i++) if (ball(g3, pt(C, i), 15).length > 2) idx.push(i);       // 홀로 떨어진 점
    C = pick(C, idx); if (count(C) < 8) return null;
    const fc = new Float64Array(count(C) * 2); for (let i = 0; i < count(C); i++) { const p = pt(C, i); fc[2 * i] = dot(p, x); fc[2 * i + 1] = dot(p, y); }
    const gc = new Grid(fc, 2, reach), out = new Uint8Array(nv); let sum = 0;
    for (let i = 0; i < nv; i++) { const p = pt(V, i); if (gc.any([dot(p, x), dot(p, y)], reach)) { out[i] = 1; sum++; } }
    out.sum = sum; return out; }
  function masked(V, t) { const idx = []; for (let i = 0; i < t.length; i++) if (t[i]) idx.push(i); return pick(V, idx); }
  function apart(A, B) {               // 두 틀의 차이: (교합면 각도, 정중선 각도, 앞니 거리 mm)
    const a = k => Math.acos(Math.min(1, Math.max(-1, A[0][k] * B[0][k] + A[1][k] * B[1][k] + A[2][k] * B[2][k]))) * 180 / Math.PI;
    return [a(2), a(1), Math.hypot(A[0][3] - B[0][3], A[1][3] - B[1][3], A[2][3] - B[2][3])]; }
  function agree(upper, lower, e) {    // 상악과 하악에서 여러 방법으로 찾은 틀 가운데 서로 가장 많이 일치하는 것 -> [틀, 일치한 수, 찾은 수]
    const got = [];
    for (const [m, d, low] of [[upper, e, false], ...(lower ? [[lower, mul(e, -1), true]] : [])]) {
      const W = every(m.V, Math.floor(count(m.V) / 50000)), n = cuspPlane(cusps(W, d), d)[1], t = toothArea(m.V, m.F, d), sets = [W];
      if (t && t.sum > 2000) sets.push(every(masked(m.V, t), Math.floor(t.sum / 50000)));
      for (const X of sets) for (const q of [d, n]) if (q) for (const r of [false, true]) {
        let a; try { a = fitArch(X, q, r); } catch (x) { continue; }
        const M = low ? turn(a.M) : a.M; if (M[0][2] * e[0] + M[1][2] * e[1] + M[2][2] * e[2] > .85) got.push([M, low]); } }
    if (!got.length) return [null, 0, 0];
    const N = got.map(([A]) => got.map(([B]) => apart(A, B))), ok = N.map(r => r.map(v => v[0] < 8 && v[1] < 8 && v[2] < 9));
    const cnt = i => ok[i].filter(Boolean).length, tot = (i, J) => J.reduce((s, j) => s + N[i][j][0] + N[i][j][1] + N[i][j][2], 0), all = i => ok[i].map((v, j) => v ? j : -1).filter(j => j >= 0);
    let k = 0; const better = (i, j) => cnt(i) !== cnt(j) ? cnt(i) > cnt(j) : got[i][1] !== got[j][1] ? !got[i][1] : tot(i, all(i)) < tot(j, all(j));
    for (let i = 1; i < got.length; i++) if (better(i, k)) k = i;
    let own = all(k).filter(i => !got[i][1]); if (!own.length) own = all(k);         // 상악에서 찾은 것이 있으면 그중 가운데 것
    const n = cnt(k); k = own.reduce((a, b) => tot(b, own) < tot(a, own) ? b : a);
    return [got[k][0], n, got.length]; }
  function odd(M, teeth) {             // 이 틀에서 본 치열이 얼마나 이상한지. 좌우가 대칭이고 앞니 뒤쪽에 놓이고 앞보다 뒤가 넓으면 0에 가깝다
    let out = 0;
    for (const V of teeth) { const n = count(V), P = new Float64Array(n * 3), x = new Float64Array(n), y = new Float64Array(n);
      for (let i = 0; i < n; i++) { const p = [V[3 * i] - M[0][3], V[3 * i + 1] - M[1][3], V[3 * i + 2] - M[2][3]];
        x[i] = P[3 * i] = p[0] * M[0][0] + p[1] * M[1][0] + p[2] * M[2][0]; y[i] = P[3 * i + 1] = p[0] * M[0][1] + p[1] * M[1][1] + p[2] * M[2][1]; }
      const g = new Dense(P, 2.5); let s = 0, k = 0, inside = 0; for (let i = 0; i < n; i += 4) { s += g.nearest([-x[i], y[i], 0], 10); k++; }
      for (let i = 0; i < n; i++) if (Math.abs(x[i]) < 36 && y[i] > -6 && y[i] < 60) inside++;
      const wide = f => { const a = []; for (let i = 0; i < n; i++) if (f(y[i])) a.push(x[i]); return a.length > 50 ? percentile(a, 98) - percentile(a, 2) : 0; };
      const back = wide(v => v > 25), front = wide(v => v < 12);
      out += s / Math.max(k, 1) + 20 * (1 - inside / Math.max(n, 1)) + 2 * (back < front) + 2 * (front < 5); }
    return out / teeth.length; }
  const ODD = 1.5;                     // 이보다 이상하면 다른 방법으로도 찾아 견준다
  function best(main, other, e, find) {            // find()로 찾은 틀이 치열 모양과 어긋나거나 못 찾았으면 여러 방법으로 찾아 견준다 -> [틀, 안내 글]
    let a = null, err = null; try { a = find(); } catch (x) { if (!(x instanceof MountError)) throw x; err = x; }
    const teeth = [];
    for (const [m, d] of [[main, e], ...(other ? [[other, mul(e, -1)]] : [])]) { const t = toothArea(m.V, m.F, d);
      if (t && t.sum > 500) teeth.push(every(masked(m.V, t), Math.floor(t.sum / 12000))); }
    if (a && (!teeth.length || odd(a.M, teeth) < ODD)) return [a.M, a.notes];
    const [M, k, n] = agree(main, other, e);
    if (a) return M && k >= 4 && odd(M, teeth) < odd(a.M, teeth) - .3 ? [M, []] : [a.M, a.notes];
    if (!M || k < 4 || (2 * k < n && odd(M, teeth.length ? teeth : [every(main.V, Math.floor(count(main.V) / 12000))]) > ODD)) throw err;
    return [M, ['어금니가 빠졌거나 치열이 짧아 여러 방법으로 견주어 자리를 정했어요. 교합판과 정중선이 맞는지 확인해 주세요.']]; }
  function single(V, F) {
    const d = facing(V, F);
    if (d) { const [M, notes] = best({ V, F }, null, d, () => arch(V, d)), W = every(V, Math.floor(count(V) / 100000)), n = count(W), X = new Float64Array(n), Y = new Float64Array(n), Z = new Float64Array(n);
      for (let i = 0; i < n; i++) { const p = [W[3 * i] - M[0][3], W[3 * i + 1] - M[1][3], W[3 * i + 2] - M[2][3]];
        X[i] = p[0] * M[0][0] + p[1] * M[1][0] + p[2] * M[2][0]; Y[i] = p[0] * M[0][1] + p[1] * M[1][1] + p[2] * M[2][1]; Z[i] = p[0] * M[0][2] + p[1] * M[1][2] + p[2] * M[2][2]; }
      const top = percentile(Z, 99.98) - 3, xs = []; let r = 0; for (let i = 0; i < n; i++) if (Z[i] > top) { xs.push(X[i]); r += Math.hypot(X[i], Y[i] - 25); }
      return { M, width: ptp(xs), radius: r / Math.max(xs.length, 1), notes }; }
    const c = mean(V), W = every(V, Math.floor(count(V) / 50000)).map((x, i) => x - c[i % 3]), n = smallestAxis(W), out = []; let err;
    for (const s of [1, -1]) { const h = along(W, mul(n, s)), top = amax(h); let k = 0; for (const x of h) if (x > top - .3) k++;
      try { out.push([k / h.length, arch(V, mul(n, s))]); } catch (e) { if (!(e instanceof MountError)) throw e; err = e; } }
    if (!out.length) throw err;
    return out.reduce((A, B) => B[0] < A[0] ? B : A)[1];
  }
  function locate(upper, lower) {      // upper, lower: {V, F} 또는 null. ({upper: 틀, lower: 틀}, 안내 글)
    if (upper && lower) {
      const U = upper.V, L = lower.V, N = near(U, L);
      if (count(N) >= 60) {
        const c = mean(N), n = smallestAxis(N.map((x, i) => x - c[i % 3])), f = [facing(upper.V, upper.F), facing(lower.V, lower.F)];
        let g = sub(mean(L), mean(U));
        if (f[0]) g = f[1] ? sub(f[0], f[1]) : f[0]; else if (f[1]) g = mul(f[1], -1);
        const e = dot(n, g) > 0 ? n : mul(n, -1), [M, notes] = best(upper, lower, e, () => arch(U, e)); return [{ upper: M, lower: M }, notes];
      }
      const a = single(upper.V, upper.F);
      return [{ upper: a.M, lower: a.M }, a.notes.concat(['상악과 하악이 서로 맞닿아 있지 않아요. 두 파일의 상대 위치는 바꾸지 않고 상악 기준으로 함께 올렸어요.'])];
    }
    if (upper) { const a = single(upper.V, upper.F); return [{ upper: a.M }, a.notes]; }
    const b = single(lower.V, lower.F); return [{ lower: turn(b.M) }, b.notes];
  }
  function inv(M) {                    // 강체 틀의 역(회전은 직교)
    const R = [[M[0][0], M[1][0], M[2][0]], [M[0][1], M[1][1], M[2][1]], [M[0][2], M[1][2], M[2][2]]], t = [M[0][3], M[1][3], M[2][3]];
    return [...R.map(r => [...r, -dot(r, t)]), [0, 0, 0, 1]];
  }
  function guessJaws(names, meshes) {  // 두 모델 중 상악의 번호와 근거. meshes: [{V, F}, {V, F}]
    const k = names.map(n => UPPER.test(n) && !LOWER.test(n) ? 1 : LOWER.test(n) && !UPPER.test(n) ? -1 : 0);
    if (k[0] !== k[1]) return [k[0] > k[1] ? 0 : 1, '파일 이름'];
    const [A, B] = meshes, N = near(A.V, B.V), fa = facing(A.V, A.F), fb = facing(B.V, B.F);
    if (count(N) >= 60) {
      const c = mean(N), n = smallestAxis(N.map((x, i) => x - c[i % 3]));
      let g = fa || fb ? sub(fa || [0, 0, 0], fb || [0, 0, 0]) : sub(mean(B.V), mean(A.V));
      const M = inv(arch(A.V, dot(n, g) > 0 ? n : mul(n, -1)).M), R = [];
      for (const [W, s] of [[A.V, -1], [B.V, 1]]) {
        const P = every(W, Math.floor(count(W) / 200000)), bins = Array.from({ length: 36 }, () => []);
        for (let i = 0; i < count(P); i++) { const p = pt(P, i), x = dot(M[0], p) + M[0][3], y = dot(M[1], p) + M[1][3] - 25, z = dot(M[2], p) + M[2][3];
          if (s * z > 1 && s * z < 4) { const j = ((Math.floor((Math.atan2(x, -y) + Math.PI) / (10 * Math.PI / 180)) % 36) + 36) % 36; bins[j].push(Math.hypot(x, y)); } }
        R.push(bins.map((b, j) => j >= 7 && j <= 28 && b.length > 5 ? percentile(b, 95) : NaN));
      }
      const dif = R[0].map((x, j) => x - R[1][j]).filter(x => !isNaN(x)).sort((a, b) => a - b);
      const med = dif.length ? (dif.length % 2 ? dif[dif.length >> 1] : (dif[dif.length / 2 - 1] + dif[dif.length / 2]) / 2) : 0;
      return [med > 0 ? 0 : 1, '치열궁 크기'];
    }
    const a = single(A.V, A.F), b = single(B.V, B.F); return [a.radius > b.radius ? 0 : 1, '치열궁 크기'];
  }
  function job({ U, L, names, guess }) {   // 뷰어가 보내는 일: 상악 U, 하악 L(없으면 null) -> {M: 올릴 틀(행 우선), notes, swapped, why}
    let up = U, lo = L, swapped = false, why = '';
    if (U && L && guess) { const [i, w] = guessJaws(names, [U, L]); if (i === 1) { up = L; lo = U; swapped = true; } why = w; }
    const [f, notes] = locate(up, lo); return { M: f.upper || f.lower, notes, swapped, why };
  }
  return { locate, guessJaws, inv, job, toothArea, MountError, UPPER, LOWER };
})();
if (typeof module !== 'undefined') module.exports = Mount;
if (typeof window === 'undefined' && typeof importScripts === 'function')   // 따로 도는 일꾼(Worker)으로 불렸을 때: 화면이 멈추지 않게 여기서 계산한다
  self.onmessage = e => { try { self.postMessage(Mount.job(e.data)); } catch (x) { self.postMessage({ err: String(x && x.message || x), user: x instanceof Mount.MountError }); } };
