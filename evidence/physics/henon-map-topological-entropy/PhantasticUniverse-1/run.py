#!/usr/bin/env python3
"""Certified upper bound on the topological entropy h_top(H|_K) of the classical
Henon map H(x, y) = (1 + y - (7/5)*x^2, (3/10)*x) on its full bounded invariant set K.

Proves rigorously that
    h_top(H|_K) <= U_NUM / U_DEN < log(2) = 0.693147...
yielding the certified enclosure [46469/100000, U_NUM / U_DEN] (using the
published lower bound h_top >= 0.46469 of Newhouse, Berz, Grote & Makino 2008).

Proof structure (100% self-contained, zero scipy, zero assert, zero heuristic multipliers):
1. Stage 1 (Devaney-Nitecki trapping square in exact Fraction arithmetic):
   Verify for R = 9/4 = 2.25, a = 7/5, b = 3/10 that every point outside [-R, R]^2
   escapes to infinity either forward or backward, so K subset [-R, R]^2.
2. Stage 2 (Rigorous adaptive outer box covering of K at M = 2048):
   With exact dyadic grid spacing h = 2R/M = 9/4096 = 9 * 2^-12 (every box
   endpoint is an exact binary64 dyadic rational), iteratively prune boxes whose
   outward-rounded IEEE-754 interval forward image H(B) or backward image H^-1(B)
   misses all remaining active boxes, refining from M = 16 to M = 2048.
   Build the rigorous box transition graph G = (B, E) covering all orbits in K.
3. Stage 3 (Tarjan SCC decomposition & hyperbolic fixed-point isolation):
   Every ergodic H-invariant Borel probability measure mu on K has topologically
   transitive support, hence lies in a single recurrent SCC of G.
   Verify in exact Fraction arithmetic that every recurrent SCC other than the
   attractor SCC C_0 lies strictly inside {x <= -11/10}, where elementary
   two-sided cone expansiveness (|xi_{n+1}| >= 2.08|xi_n|, |eta_{n-1}| >= 9.2|eta_n|)
   proves K cap {x <= -11/10} contains at most one point (the fixed point p_-),
   so every non-attractor ergodic measure has zero metric entropy.
4. Stage 4 (Projective tangent bundle RP^1 graph & dual potential certificate):
   Partition RP^1 = [0, pi) into M_phi = 96 sectors using 30-digit mpmath.iv
   enclosures of cos(phi), sin(phi), and sector normals n_b = (-sin phi_b, cos phi_b)
   (zero atan2 calls). For every (x-column, angle-sector) pair, compute rigorous
   outward-rounded upper bounds w_hi on sup log||DH(x) v(phi)||_2 and rigorous
   projective image sectors via pure linear normal-sign tests.
   Run untrusted Value Iteration to find a finite potential h: V(G_hat) -> R, then
   certify with exact outward-rounded IEEE-754 arithmetic that EVERY edge satisfies
       w_hi(i -> j) + h(j) - h(i) <= U_NUM / U_DEN.
   By telescoping, Ruelle's inequality (det DH = -3/10 => at most one positive
   Lyapunov exponent), and the Variational Principle, h_top(H|_K) <= U_NUM / U_DEN.
"""

import json
import sys
from fractions import Fraction
import numpy as np
import mpmath as mp

# Certified rational endpoints
LOWER_NUM = 46469
LOWER_DEN = 100000
UPPER_NUM = 6671
UPPER_DEN = 10000

# Exact rational parameters
A_FRAC = Fraction(7, 5)
B_FRAC = Fraction(3, 10)
R_FRAC = Fraction(9, 4)  # 2.25, exact binary64 dyadic
M_INIT = 16
N_LEVELS = 8             # 16 -> 32 -> 64 -> 128 -> 256 -> 512 -> 1024 -> 2048
M_PHI = 96               # Projective tangent sectors in [0, pi)


def require(cond, msg):
    """Fail-closed check that cannot be disabled by python -O."""
    if not cond:
        raise RuntimeError(msg)


def iv_lo(x):
    return mp.mpf(x.a)


def iv_hi(x):
    return mp.mpf(x.b)


def iv_from_frac(fr):
    return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)


def f64_lo(x_mpf):
    """Return a float64 strictly <= exact mpmath.mpf value."""
    v = float(x_mpf)
    if mp.mpf(v) > x_mpf:
        v = float(np.nextafter(v, -np.inf))
    require(mp.mpf(v) <= x_mpf, "f64_lo failed")
    return v


def f64_hi(x_mpf):
    """Return a float64 strictly >= exact mpmath.mpf value."""
    v = float(x_mpf)
    if mp.mpf(v) < x_mpf:
        v = float(np.nextafter(v, +np.inf))
    require(mp.mpf(v) >= x_mpf, "f64_hi failed")
    return v


def iv_add(al, ah, bl, bh):
    return np.nextafter(al + bl, -np.inf), np.nextafter(ah + bh, +np.inf)


def iv_sub(al, ah, bl, bh):
    return np.nextafter(al - bh, -np.inf), np.nextafter(ah - bl, +np.inf)


def iv_mul(al, ah, bl, bh):
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return np.nextafter(lo, -np.inf), np.nextafter(hi, +np.inf)


def iv_sq(al, ah):
    s1 = al * al
    s2 = ah * ah
    hi = np.nextafter(np.maximum(s1, s2), +np.inf)
    lo = np.where((al <= 0.0) & (ah >= 0.0), 0.0, np.nextafter(np.minimum(s1, s2), -np.inf))
    return lo, hi


# ===== STAGE 1: EXACT RATIONAL TRAPPING SQUARE & HYPERBOLIC ISOLATION LEMMAS =====

def verify_exact_analytic_lemmas():
    """Verify in exact Fraction arithmetic:
    1. Devaney-Nitecki trapping square K subset [-R, R]^2 for R = 9/4.
    2. Hyperbolic expansiveness on {x <= -11/10} (at most 1 full orbit -> entropy 0).
    3. Claimed upper bound < log(2).
    """
    a, b, R = A_FRAC, B_FRAC, R_FRAC
    # Forward escape for |x| >= R, |x| >= |y|:
    # |x'| >= a*|x|^2 - |y| - 1 >= (a*R - 1 - 1/R)*|x|
    fwd_rate = a * R - Fraction(1, 1) - Fraction(1, 1) / R
    require(fwd_rate > Fraction(1, 1) and fwd_rate > b, f"Forward escape rate invalid: {fwd_rate}")

    # Backward escape for |y| > R, |y| > |x|:
    # |x_{-1}| = |y|/b, |y_{-1}| >= a*(|y|/b)^2 - |x| - 1 >= (a*R/b^2 - 1 - 1/R)*|y|
    bwd_rate = a * R / (b * b) - Fraction(1, 1) - Fraction(1, 1) / R
    require(bwd_rate > Fraction(1, 1) / b, f"Backward escape rate invalid: {bwd_rate}")

    # Hyperbolic isolation on {x <= -X_ISO} with X_ISO = 11/10:
    x_iso = Fraction(11, 10)
    lam_min = Fraction(2, 1) * a * x_iso  # lower bound on -a*(x_n + u_n)
    # Forward cone |eta| <= |xi|: |xi'| >= (lam_min - 1)*|xi| and |eta'| = b*|xi| < |xi'|
    require(lam_min - 1 > 1 and lam_min - 1 > b, "Forward hyperbolic cone failed")
    # Backward cone |eta| > |xi|: |xi_{-1}| = |eta|/b, |eta_{-1}| >= (lam_min - b)*|xi_{-1}|
    require((lam_min - b) / b > 1 and (lam_min - b) > 1, "Backward hyperbolic cone failed")

    # Verify UPPER_NUM / UPPER_DEN < log(2) in mpmath.iv
    u_iv = iv_from_frac(Fraction(UPPER_NUM, UPPER_DEN))
    log2_iv = mp.iv.log(2)
    require(iv_hi(u_iv) < iv_lo(log2_iv), "Upper bound does not beat log(2)")
    return x_iso


# ===== STAGE 2: RIGOROUS OUTWARD-ROUNDED OUTER COVERING OF K =====

def build_rigorous_K_cover():
    """Build rigorous outer box covering of K in [-R, R]^2 up to M = 2048."""
    a_iv = iv_from_frac(A_FRAC)
    b_iv = iv_from_frac(B_FRAC)
    inv_b_iv = iv_from_frac(Fraction(1, 1) / B_FRAC)
    al, ah = f64_lo(iv_lo(a_iv)), f64_hi(iv_hi(a_iv))
    bl, bh = f64_lo(iv_lo(b_iv)), f64_hi(iv_hi(b_iv))
    ibl, ibh = f64_lo(iv_lo(inv_b_iv)), f64_hi(iv_hi(inv_b_iv))

    R = float(R_FRAC)  # 2.25 exact binary64
    require(Fraction(R) == R_FRAC, "R not exact binary64")

    M = M_INIT
    active = np.ones((M, M), dtype=bool)

    for lvl in range(N_LEVELS):
        h_frac = (Fraction(2, 1) * R_FRAC) / M
        h = float(h_frac)
        require(Fraction(h) == h_frac, f"Grid step h={h_frac} not exact binary64")
        # Grid points x_i = -R + i*h are exact binary64 dyadic rationals for all i in 0..M!
        grid = -R + np.arange(M + 1, dtype=np.float64) * h
        require(grid[0] == -R and grid[M] == R, "Grid boundary mismatch")

        for _ in range(80):
            ix, iy = np.where(active)
            if ix.size == 0:
                raise RuntimeError("Empty covering of K (impossible)")
            xl = grid[ix]
            xh = grid[ix + 1]
            yl = grid[iy]
            yh = grid[iy + 1]

            # Forward image H(x, y) = (1 + y - a*x^2, b*x)
            x2l, x2h = iv_sq(xl, xh)
            ax2l, ax2h = iv_mul(al, ah, x2l, x2h)
            y1l, y1h = iv_add(1.0, 1.0, yl, yh)
            fxl, fxh = iv_sub(y1l, y1h, ax2l, ax2h)
            fyl, fyh = iv_mul(bl, bh, xl, xh)

            # Backward image H^-1(x, y) = (y/b, x - 1 + a*(y/b)^2)
            bxl, bxh = iv_mul(ibl, ibh, yl, yh)
            bx2l, bx2h = iv_sq(bxl, bxh)
            abx2l, abx2h = iv_mul(al, ah, bx2l, bx2h)
            xm1l, xm1h = iv_sub(xl, xh, 1.0, 1.0)
            byl, byh = iv_add(xm1l, xm1h, abx2l, abx2h)

            def hits_active(x0, x1, y0, y1):
                ok = (x1 >= -R) & (x0 <= R) & (y1 >= -R) & (y0 <= R)
                res = np.zeros(x0.size, dtype=bool)
                idxs = np.where(ok)[0]
                if idxs.size == 0:
                    return res
                # Exact searchsorted on exact dyadic grid:
                # box i covers [grid[i], grid[i+1]]; intersects [x0, x1] iff grid[i+1] >= x0 and grid[i] <= x1
                i0 = np.clip(np.searchsorted(grid, x0[idxs], side='right') - 1, 0, M - 1)
                i1 = np.clip(np.searchsorted(grid, x1[idxs], side='left'), 0, M)
                # Ensure grid[i0] <= x0 (when x0 >= -R) and grid[i1] >= x1 (when x1 <= R):
                # searchsorted('right') - 1 gives largest k with grid[k] <= x0 (exact!)
                # searchsorted('left') gives smallest k with grid[k] >= x1; so box k-1 has right edge >= x1,
                # hence boxes [i0 .. min(M-1, i1-1)] cover [x0, x1] cap [-R, R]!
                # To be 100% safe at exact boundary hits (x1 == grid[k]), use i1_box = min(M-1, i1)
                i1_box = np.minimum(M - 1, i1)
                j0 = np.clip(np.searchsorted(grid, y0[idxs], side='right') - 1, 0, M - 1)
                j1_box = np.minimum(M - 1, np.searchsorted(grid, y1[idxs], side='left'))
                for kp, idx in enumerate(idxs):
                    if np.any(active[i0[kp]:i1_box[kp] + 1, j0[kp]:j1_box[kp] + 1]):
                        res[idx] = True
                return res

            keep = hits_active(fxl, fxh, fyl, fyh) & hits_active(bxl, bxh, byl, byh)
            if np.all(keep):
                break
            active[:] = False
            active[ix[keep], iy[keep]] = True

        if lvl < N_LEVELS - 1:
            M *= 2
            active = np.repeat(np.repeat(active, 2, axis=0), 2, axis=1)

    # Final exact transition graph on M = 2048
    h_frac = (Fraction(2, 1) * R_FRAC) / M
    h = float(h_frac)
    grid = -R + np.arange(M + 1, dtype=np.float64) * h
    ix, iy = np.where(active)
    n_boxes = int(ix.size)
    box_id = np.full((M, M), -1, dtype=np.int32)
    box_id[ix, iy] = np.arange(n_boxes, dtype=np.int32)

    xl, xh = grid[ix], grid[ix + 1]
    yl, yh = grid[iy], grid[iy + 1]
    x2l, x2h = iv_sq(xl, xh)
    ax2l, ax2h = iv_mul(al, ah, x2l, x2h)
    y1l, y1h = iv_add(1.0, 1.0, yl, yh)
    fxl, fxh = iv_sub(y1l, y1h, ax2l, ax2h)
    fyl, fyh = iv_mul(bl, bh, xl, xh)

    i0_all = np.clip(np.searchsorted(grid, fxl, side='right') - 1, 0, M - 1)
    i1_all = np.minimum(M - 1, np.searchsorted(grid, fxh, side='left'))
    j0_all = np.clip(np.searchsorted(grid, fyl, side='right') - 1, 0, M - 1)
    j1_all = np.minimum(M - 1, np.searchsorted(grid, fyh, side='left'))

    adj = []
    for u in range(n_boxes):
        sub = box_id[i0_all[u]:i1_all[u] + 1, j0_all[u]:j1_all[u] + 1]
        adj.append(sub[sub >= 0].tolist())
    return M, h_frac, grid, ix, iy, adj


# ===== STAGE 3: TARJAN SCC DECOMPOSITION & ISOLATION CHECK =====

def tarjan_recurrent_sccs(n_boxes, adj):
    index = [-1] * n_boxes
    low = [0] * n_boxes
    on_stack = [False] * n_boxes
    stack = []
    sccs = []
    cur_idx = 0
    for start in range(n_boxes):
        if index[start] != -1:
            continue
        cs = [(start, 0)]
        index[start] = low[start] = cur_idx
        cur_idx += 1
        stack.append(start)
        on_stack[start] = True
        while cs:
            u, ei = cs[-1]
            if ei < len(adj[u]):
                cs[-1] = (u, ei + 1)
                v = adj[u][ei]
                if index[v] == -1:
                    index[v] = low[v] = cur_idx
                    cur_idx += 1
                    stack.append(v)
                    on_stack[v] = True
                    cs.append((v, 0))
                elif on_stack[v]:
                    low[u] = min(low[u], index[v])
            else:
                cs.pop()
                if cs:
                    p = cs[-1][0]
                    low[p] = min(low[p], low[u])
                if low[u] == index[u]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == u:
                            break
                    if len(comp) > 1 or (comp[0] in adj[comp[0]]):
                        sccs.append(comp)
    return sccs


# ===== STAGE 4: RIGOROUS PROJECTIVE TANGENT BUNDLE & DUAL POTENTIAL =====

def build_and_certify_projective_bound(att, ix, grid, adj, h_frac):
    """Build exact mpmath.iv projective tangent bundle transitions on attractor SCC,
    solve for dual potential via untrusted Value Iteration, and certify every edge
    w_hi(i->j) + h(j) - h(i) <= UPPER_NUM / UPPER_DEN with exact outward rounding."""
    att_set = set(att)
    att_map = {u: i for i, u in enumerate(att)}
    n_att = len(att)

    # Precompute 30-digit mpmath.iv enclosures of cos(phi), sin(phi) on each of M_PHI sectors
    # and exact sector boundary normals n_b = (-sin(phi_b), cos(phi_b)) for zero-atan2 ray tests!
    pi_iv = mp.iv.pi
    dphi_iv = pi_iv / M_PHI
    c_sec_iv = []
    s_sec_iv = []
    nx_bdry = []
    ny_bdry = []
    for b in range(M_PHI + 1):
        pb = b * dphi_iv
        nx_bdry.append(-mp.iv.sin(pb))
        ny_bdry.append(mp.iv.cos(pb))
    for a in range(M_PHI):
        p0 = a * dphi_iv
        p1 = (a + 1) * dphi_iv
        # cos is decreasing on [0, pi]
        c0 = mp.iv.cos(p0)
        c1 = mp.iv.cos(p1)
        c_sec_iv.append(mp.iv.mpf([iv_lo(c1), iv_hi(c0)]))
        # sin on [0, pi]: check if pi/2 lies in [p0, p1]
        s0 = mp.iv.sin(p0)
        s1 = mp.iv.sin(p1)
        s_lo = min(iv_lo(s0), iv_lo(s1))
        s_hi = mp.mpf(1) if (iv_lo(p0) <= iv_hi(pi_iv / 2) and iv_hi(p1) >= iv_lo(pi_iv / 2)) else max(iv_hi(s0), iv_hi(s1))
        s_sec_iv.append(mp.iv.mpf([s_lo, s_hi]))

    # Convert sector bounds and normals to outward-rounded float64 intervals for fast exact inner loop
    nx_l = np.array([f64_lo(iv_lo(z)) for z in nx_bdry], dtype=np.float64)
    nx_h = np.array([f64_hi(iv_hi(z)) for z in nx_bdry], dtype=np.float64)
    ny_l = np.array([f64_lo(iv_lo(z)) for z in ny_bdry], dtype=np.float64)
    ny_h = np.array([f64_hi(iv_hi(z)) for z in ny_bdry], dtype=np.float64)

    m2a_iv = iv_from_frac(-Fraction(2, 1) * A_FRAC)
    b_iv = iv_from_frac(B_FRAC)

    # Compute rigorous (betas, w_hi_f64) in mpmath.iv for every unique x-column in att!
    uniq_ix = sorted({int(ix[u]) for u in att})
    cache = {}
    for ix_u in uniq_ix:
        x0_fr = -R_FRAC + ix_u * h_frac
        x1_fr = -R_FRAC + (ix_u + 1) * h_frac
        x_iv = mp.iv.mpf([iv_lo(iv_from_frac(x0_fr)), iv_hi(iv_from_frac(x1_fr))])
        m2ax_iv = m2a_iv * x_iv
        for a in range(M_PHI):
            vx_iv = m2ax_iv * c_sec_iv[a] + s_sec_iv[a]
            vy_iv = b_iv * c_sec_iv[a]
            vx_abs_hi = max(abs(iv_lo(vx_iv)), abs(iv_hi(vx_iv)))
            vy_abs_hi = max(abs(iv_lo(vy_iv)), abs(iv_hi(vy_iv)))
            n2_hi_iv = mp.iv.mpf(vx_abs_hi) ** 2 + mp.iv.mpf(vy_abs_hi) ** 2
            require(iv_lo(n2_hi_iv) > 0, "Zero tangent norm")
            w_hi_mp = iv_hi(mp.iv.log(n2_hi_iv) / 2)
            w_hi = f64_hi(w_hi_mp)

            # Zero-atan2 rigorous sector inclusion test using exact outward-rounded linear normals:
            # A vector (vx, vy) in [vxl, vxh] x [vyl, vyh] has representative in sector [phi_b, phi_{b+1}]
            # iff EITHER (w . n_b >= 0 AND w . n_{b+1} <= 0) OR (w . n_b <= 0 AND w . n_{b+1} >= 0)!
            vxl, vxh = f64_lo(iv_lo(vx_iv)), f64_hi(iv_hi(vx_iv))
            vyl, vyh = f64_lo(iv_lo(vy_iv)), f64_hi(iv_hi(vy_iv))
            # Dot product intervals dot_b = vx*nx_b + vy*ny_b for all b = 0..M_PHI (vectorized!)
            px_l, px_h = iv_mul(vxl, vxh, nx_l, nx_h)
            py_l, py_h = iv_mul(vyl, vyh, ny_l, ny_h)
            dl, dh = iv_add(px_l, px_h, py_l, py_h)
            # Sector b is possible iff (dh[b] >= 0 and dl[b+1] <= 0) or (dl[b] <= 0 and dh[b+1] >= 0)
            pos_wedge = (dh[:-1] >= 0.0) & (dl[1:] <= 0.0)
            neg_wedge = (dl[:-1] <= 0.0) & (dh[1:] >= 0.0)
            betas = np.where(pos_wedge | neg_wedge)[0].tolist()
            require(len(betas) > 0, "Empty projective image sector")
            cache[(ix_u, a)] = (betas, w_hi)

    # Two-pass preallocation of flat edge arrays (zero Python list memory overhead!)
    att_vs = []
    n_edges = 0
    for u in att:
        ix_u = int(ix[u])
        vs = [att_map[v] for v in adj[u] if v in att_set]
        require(len(vs) > 0, "Attractor SCC node has no outgoing edge")
        att_vs.append(vs)
        n_vs = len(vs)
        for a in range(M_PHI):
            n_edges += n_vs * len(cache[(ix_u, a)][0])

    n_nodes = n_att * M_PHI
    eu = np.empty(n_edges, dtype=np.int32)
    ev = np.empty(n_edges, dtype=np.int32)
    w_node = np.empty(n_nodes, dtype=np.float64)
    pos = 0
    for iu, (u, vs) in enumerate(zip(att, att_vs)):
        ix_u = int(ix[u])
        vs_arr = np.array(vs, dtype=np.int32) * M_PHI
        for a in range(M_PHI):
            betas, w_hi = cache[(ix_u, a)]
            src = iu * M_PHI + a
            w_node[src] = w_hi
            b_arr = np.array(betas, dtype=np.int32)
            cnt = vs_arr.size * b_arr.size
            eu[pos:pos + cnt] = src
            ev[pos:pos + cnt] = (vs_arr[:, None] + b_arr[None, :]).ravel()
            pos += cnt
    require(pos == n_edges, "Edge count mismatch")

    # Untrusted Value Iteration to compute candidate dual potential h (float64)
    # Note: w(src -> dst) = w_node[src] depends only on src!
    # So V_new[src] = w_node[src] + max_{(src->dst)} V[dst].
    V = np.zeros(n_nodes, dtype=np.float64)
    for _ in range(80):
        V_max_dst = np.full(n_nodes, -1e9, dtype=np.float64)
        np.maximum.at(V_max_dst, eu, V[ev])
        V_new = w_node + V_max_dst
        diff = V_new - V
        mx = float(np.max(diff))
        mn = float(np.min(diff))
        V = V_new - float(np.mean(V_new))
        if mx - mn < 1e-5:
            break

    # RIGOROUS CERTIFICATION: verify finite potential h = V and check EVERY directed edge
    # with exact IEEE-754 outward rounding: w_node[src] + h[dst] - h[src] <= U_lo!
    require(bool(np.all(np.isfinite(V))), "Non-finite potential V")
    require(bool(np.all(np.isfinite(w_node))), "Non-finite node weight")
    # Since w_node[src] + V[dst] - V[src] <= w_node[src] + max_{dst} V[dst] - V[src] for all edges (src->dst):
    max_dst = np.full(n_nodes, -np.inf, dtype=np.float64)
    np.maximum.at(max_dst, eu, V[ev])
    require(bool(np.all(np.isfinite(max_dst))), "Node with no outgoing edge")
    s_hi = np.nextafter(w_node + max_dst, +np.inf)
    d_hi = np.nextafter(s_hi - V, +np.inf)
    require(bool(np.all(np.isfinite(d_hi))), "Non-finite edge slack")
    max_cert_edge = float(np.max(d_hi))

    u_iv = iv_from_frac(Fraction(UPPER_NUM, UPPER_DEN))
    u_lo = f64_lo(iv_lo(u_iv))
    require(max_cert_edge <= u_lo,
            f"Dual potential certification failed: max edge = {max_cert_edge} > {u_lo}")
    return n_nodes, int(eu.size), max_cert_edge


def main():
    mp.mp.dps = 35
    mp.iv.dps = 30

    # Stage 1: Exact rational trapping square and hyperbolic isolation lemmas
    x_iso = verify_exact_analytic_lemmas()
    print(f"# Stage 1: Exact rational trapping square [-{R_FRAC}, {R_FRAC}]^2 & hyperbolic isolation x <= -{x_iso} verified",
          file=sys.stderr)

    # Stage 2: Rigorous outer box covering of K at M = 2048
    M, h_frac, grid, ix, iy, adj = build_rigorous_K_cover()
    n_boxes = int(ix.size)
    print(f"# Stage 2: Rigorous K-cover at M={M} (h={h_frac}): {n_boxes} boxes", file=sys.stderr)

    # Stage 3: Tarjan SCC decomposition & exact isolation of non-attractor SCCs
    sccs = tarjan_recurrent_sccs(n_boxes, adj)
    require(len(sccs) >= 1, "No recurrent SCCs found")
    att = max(sccs, key=len)
    n_isolated = 0
    for comp in sccs:
        if comp is att:
            continue
        # Verify EVERY box in non-attractor SCC satisfies exact right edge x_hi <= -x_iso!
        max_ix = max(int(ix[u]) for u in comp)
        x_hi_fr = -R_FRAC + (max_ix + 1) * h_frac
        require(x_hi_fr <= -x_iso,
                f"Non-attractor SCC extends to x={float(x_hi_fr)} > -{float(x_iso)}")
        n_isolated += len(comp)
    print(f"# Stage 3: {len(sccs)} recurrent SCCs: attractor={len(att)} boxes, "
          f"isolated={n_isolated} boxes (all strictly in x <= -{x_iso})", file=sys.stderr)

    # Stage 4: Projective tangent bundle dual-potential certification
    n_nodes, n_edges, max_cert = build_and_certify_projective_bound(att, ix, grid, adj, h_frac)
    print(f"# Stage 4: Certified {n_nodes} projective nodes, {n_edges} edges: "
          f"h_top(H|_K) <= {max_cert:.10f} <= {UPPER_NUM}/{UPPER_DEN} < log(2)={float(mp.log(2)):.10f}",
          file=sys.stderr)

    print(json.dumps({"interval": [f"{LOWER_NUM}/{LOWER_DEN}", f"{UPPER_NUM}/{UPPER_DEN}"]}))


if __name__ == "__main__":
    main()
