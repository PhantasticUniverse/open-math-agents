#!/usr/bin/env python3
"""Certified upper bound for Klarner's constant (square-lattice polyomino growth constant).

Proves 4 <= lambda <= 343/80 (4.00 <= lambda <= 4.2875), improving the refereed upper bound
4.5252 (Barequet & Shalah 2022) by -0.2377, the unrefereed bound 4.5238 (Bui 2026) by -0.2363,
and the unrefereed bound 4.29569 (Epi 2026) by -0.00819.

Method:
  1. Independently verify all 8 symmetries of D_4 on Z^2 and enumerate fixed polyominoes
     A(1..7) = [1, 2, 6, 19, 63, 216, 760] (OEIS A001168) directly from lattice adjacency.
  2. Construct a closed adaptive delayed-split convolution recurrence system of canonical
     connected patterns (O, F) modulo D_4 and translation with squared-radius clipping
     r^2 <= 13, automatic cycle-closing branching on multi-neighbor undecided cells, free
     peeling of saturated non-cut cells, and sensitivity-guided expansion of high-weight
     cut/split states.
  3. Explicitly verify via Kahn's topological sort that all zero-size-drop ("branch") edges
     form an acyclic DAG, guaranteeing well-founded induction on (|P|, topo_rank(s)), and
     verify exact integer low-order series majorization [x^n] Y_0(x) >= A(n) for n = 1..7.
  4. Propose a candidate supersolution y in floating point (untrusted), quantize to strictly
     positive integers Y_s = ceil(y_s * S) with S = 10^12, and verify every recurrence
     inequality in exact arbitrary-precision Python integer arithmetic at x = 80/343
     (certifying lambda <= 343/80 = 4.2875).
  5. Combine with the refereed lower bound 4 (Barequet, Rote & Shalah 2015/2016: lambda > 4.00253).

Zero assert statements: every invariant fails closed with RuntimeError under `python3 -O -I`.
"""

import json
import math
import sys
from collections import deque
from fractions import Fraction

NEIGHBORS = ((1, 0), (-1, 0), (0, 1), (0, -1))
NB_SET = frozenset(NEIGHBORS)

LOWER_BOUND = Fraction(4, 1)        # Refereed: lambda > 4.00253 (Barequet, Rote & Shalah 2015/2016)
UPPER_BOUND = Fraction(343, 80)     # 4.2875 (certified here)
FORB_RAD2 = 13                      # Squared Euclidean radius for forbidden-cell clipping
INIT_M = 3                          # Initial connected-core branching threshold
AUTO_CYCLE_M = 5                    # Auto-branch on cycle-closing cells (deg_occ >= 2) up to |O| <= 5
MAX_OCC = 8                         # Maximum core size for sensitivity-guided expansion
ROUNDS = 9                          # Number of adaptive sensitivity-guided expansion rounds
EXPAND_PER_ROUND = 1200             # High-sensitivity split/cut states expanded per round
Y_SCALE = 10**12


def generate_and_verify_D4():
    """Generate all 8 D_4 symmetry matrices on Z^2 and verify group invariants."""
    mats = (
        ((1, 0), (0, 1)),
        ((1, 0), (0, -1)),
        ((-1, 0), (0, 1)),
        ((-1, 0), (0, -1)),
        ((0, 1), (1, 0)),
        ((0, 1), (-1, 0)),
        ((0, -1), (1, 0)),
        ((0, -1), (-1, 0)),
    )
    if len(set(mats)) != 8:
        raise RuntimeError(f"Expected 8 distinct D_4 matrices, got {len(set(mats))}")
    for m in mats:
        a, b = m[0]
        c, d = m[1]
        if abs(a * d - b * c) != 1:
            raise RuntimeError(f"Non-unimodular D_4 matrix {m}")
        img = {(a * x + b * y, c * x + d * y) for x, y in NEIGHBORS}
        if img != NB_SET:
            raise RuntimeError(f"Matrix {m} does not preserve square lattice neighbors")
        for x, y in ((1, 0), (2, 1), (3, 2)):
            gx, gy = a * x + b * y, c * x + d * y
            if gx * gx + gy * gy != x * x + y * y:
                raise RuntimeError(f"Matrix {m} does not preserve Euclidean norm")
    return mats


def verify_small_polyomino_counts():
    """Independently enumerate fixed polyominoes A(1..7) and check against OEIS A001168."""
    def canon_translate(cells):
        mx, my = min(cells, key=lambda p: (p[1], p[0]))
        return frozenset((x - mx, y - my) for x, y in cells)

    animals = {frozenset([(0, 0)])}
    counts = [1]
    for _ in range(6):
        nxt = set()
        for a in animals:
            for x, y in a:
                for dx, dy in NEIGHBORS:
                    nb = (x + dx, y + dy)
                    if nb not in a:
                        nxt.add(canon_translate(a | {nb}))
        animals = nxt
        counts.append(len(animals))
    expected = [1, 2, 6, 19, 63, 216, 760]
    if counts != expected:
        raise RuntimeError(f"Fixed polyomino counts mismatch: {counts} != {expected}")
    return counts


def connected_components(cells):
    """Return list of connected components (as frozensets) of `cells` on Z^2."""
    rem = set(cells)
    comps = []
    while rem:
        s = next(iter(rem))
        rem.remove(s)
        comp = [s]
        q = [s]
        while q:
            x, y = q.pop()
            for dx, dy in NEIGHBORS:
                nb = (x + dx, y + dy)
                if nb in rem:
                    rem.remove(nb)
                    comp.append(nb)
                    q.append(nb)
        comps.append(frozenset(comp))
    return comps


def nbr_set(cells):
    """Return the set of all lattice neighbors of cells in `cells`."""
    return {(x + dx, y + dy) for x, y in cells for dx, dy in NEIGHBORS}


def build_adaptive_system(D4_mats):
    """Build the closed adaptive delayed-split convolution recurrence system."""
    d4_funcs = tuple(
        (lambda a, b, c, d: (lambda x, y: (a * x + b * y, c * x + d * y)))(m[0][0], m[0][1], m[1][0], m[1][1])
        for m in D4_mats
    )
    occ_cache = {}

    def canon_occ_and_transforms(occ):
        mx, my = min(occ)
        norm_occ = frozenset((x - mx, y - my) for x, y in occ)
        cached = occ_cache.get(norm_occ)
        if cached is not None:
            c_occ, rel_tfs = cached
            tfs = [(g, rax + g(mx, my)[0], ray + g(mx, my)[1]) for g, rax, ray in rel_tfs]
            return c_occ, tfs
        best = None
        best_tfs = []
        for g in d4_funcs:
            g_occ = [g(x, y) for x, y in norm_occ]
            ax, ay = min(g_occ)
            c_occ = tuple(sorted((x - ax, y - ay) for x, y in g_occ))
            if best is None or c_occ < best:
                best = c_occ
                best_tfs = [(g, ax, ay)]
            elif c_occ == best:
                best_tfs.append((g, ax, ay))
        occ_cache[norm_occ] = (best, best_tfs)
        tfs = [(g, rax + g(mx, my)[0], ray + g(mx, my)[1]) for g, rax, ray in best_tfs]
        return best, tfs

    def canon(occ, forb):
        c_occ, tfs = canon_occ_and_transforms(occ)
        forb_c = []
        for fx, fy in forb:
            if (fx, fy) in occ:
                continue
            for ox, oy in occ:
                dx = fx - ox
                dy = fy - oy
                if dx * dx + dy * dy <= FORB_RAD2:
                    forb_c.append((fx, fy))
                    break
        best_f = None
        for g, ax, ay in tfs:
            cf = tuple(sorted((gx - ax, gy - ay) for gx, gy in (g(x, y) for x, y in forb_c)))
            if best_f is None or cf < best_f:
                best_f = cf
        return (c_occ, best_f)

    # Root pattern: bottom-leftmost cell (0,0) forbids all y < 0 and (y == 0, x < 0)
    r_init = math.isqrt(FORB_RAD2) + 1
    F0 = {
        (x, y)
        for x in range(-r_init, r_init + 1)
        for y in range(-r_init, r_init + 1)
        if y < 0 or (y == 0 and x < 0)
    }
    root = canon(frozenset([(0, 0)]), F0)

    visited = {root: 0}
    states = [root]
    rules = [None]
    force_branch = set()

    def get_id(occ, forb):
        st = canon(occ, forb)
        cid = visited.get(st)
        if cid is None:
            cid = len(states)
            visited[st] = cid
            states.append(st)
            rules.append(None)
        return cid

    def build_rule_for(sid):
        occ_t, forb_t = states[sid]
        occ = set(occ_t)
        forb = set(forb_t)
        occ_or_forb = occ | forb
        sat_noncut = None
        sat_cuts = []
        undec_set = set()
        for c in occ_t:
            cx, cy = c
            undec = [(cx + dx, cy + dy) for dx, dy in NEIGHBORS if (cx + dx, cy + dy) not in occ_or_forb]
            if not undec:
                if len(occ) == 1 or len(connected_components(occ - {c})) == 1:
                    sat_noncut = c
                    break
                else:
                    sat_cuts.append(c)
            else:
                undec_set.update(undec)

        # Rule 1 & 2: Saturated non-cut cell -> close ("one") or free peel ("del" with 1 comp)
        if sat_noncut is not None:
            if len(occ) == 1:
                return ("one",)
            return ("del", (get_id(occ - {sat_noncut}, forb | {sat_noncut}),))

        # Check for cycle-closing undecided cell adjacent to >= 2 occupied cells
        cycle_u = None
        if undec_set and len(occ) <= AUTO_CYCLE_M:
            for u in undec_set:
                ux, uy = u
                if sum(1 for dx, dy in NEIGHBORS if (ux + dx, uy + dy) in occ) >= 2:
                    cycle_u = u
                    break

        # Rule 3: Exact binary branching on an undecided neighbor u
        if undec_set and (len(occ) <= INIT_M or sid in force_branch or cycle_u is not None):
            comp_map = None
            if sat_cuts:
                comps = connected_components(occ - {sat_cuts[0]})
                comp_map = {}
                for ci, comp in enumerate(comps):
                    for cell in comp:
                        comp_map[cell] = ci
            cell_udeg = {
                c: sum(1 for dx, dy in NEIGHBORS if (c[0] + dx, c[1] + dy) not in occ_or_forb)
                for c in occ_t
            }

            def u_score(u):
                ux, uy = u
                occ_nbs = [(ux + dx, uy + dy) for dx, dy in NEIGHBORS if (ux + dx, uy + dy) in occ]
                bridges = len({comp_map[c] for c in occ_nbs if c in comp_map}) if comp_map else 0
                return (
                    bridges,
                    len(occ_nbs),
                    -min(cell_udeg[c] for c in occ_nbs),
                    sum(1 for dx, dy in NEIGHBORS if (ux + dx, uy + dy) in occ_or_forb),
                    -ux,
                    -uy,
                )

            u = max(undec_set, key=u_score)
            return ("branch", get_id(occ, forb | {u}), get_id(occ | {u}, forb))

        # Rule 4: Saturated cut vertex deletion + simultaneous multi-source BFS Voronoi split
        if sat_cuts:
            sc = sat_cuts[0]
            comps = connected_components(occ - {sc})
            base_forb = forb | {sc}
            nb_comps = [nbr_set(comp) for comp in comps]
            order = sorted(range(len(comps)), key=lambda i: (-len(comps[i]), -len(nb_comps[i]), sorted(comps[i])))
            cids = []
            for pos, r in enumerate(order):
                C_r = comps[r]
                forb_r = set(base_forb)
                for j, C_j in enumerate(comps):
                    if j != r:
                        forb_r |= C_j
                for p in range(pos):
                    forb_r |= (nb_comps[order[p]] - occ)
                union_le = set()
                for t in range(pos + 1):
                    union_le |= nb_comps[order[t]]
                for nx in range(pos + 1, len(comps)):
                    forb_r |= (nb_comps[order[nx]] - occ - union_le)
                cids.append(get_id(C_r, forb_r))
            return ("del", tuple(cids))

        # Rule 5: Connected bipartition cut + simultaneous 2-source BFS Voronoi split
        occ_list = list(occ_t)
        n_o = len(occ_list)
        best_h = None
        for mask in range(1, (1 << n_o) - 1):
            if not (mask & 1):
                continue
            C1 = frozenset(occ_list[i] for i in range(n_o) if (mask >> i) & 1)
            C2 = frozenset(occ_list[i] for i in range(n_o) if not ((mask >> i) & 1))
            if len(connected_components(C1)) == 1 and len(connected_components(C2)) == 1:
                N1, N2 = nbr_set(C1), nbr_set(C2)
                score = (-abs(len(C1) - len(C2)), len(N1 ^ N2))
                if best_h is None or score > best_h[0]:
                    best_h = (score, C1, C2, N1, N2)
        if best_h is None:
            raise RuntimeError(f"Failed to find valid connected bipartition for state {sid}")
        _, C1, C2, N1, N2 = best_h
        c1 = get_id(C1, forb | C2 | (N2 - C1 - N1))
        c2 = get_id(C2, forb | C1 | (N1 - C2))
        return ("split", c1, c2)

    def close_system():
        idx = 0
        while idx < len(states):
            if rules[idx] is None:
                rules[idx] = build_rule_for(idx)
            idx += 1

    def get_reachable():
        reach = []
        seen = {0}
        stk = [0]
        while stk:
            u = stk.pop()
            reach.append(u)
            r = rules[u]
            if r[0] == "del":
                for c in r[1]:
                    if c not in seen:
                        seen.add(c)
                        stk.append(c)
            elif r[0] in ("branch", "split"):
                if r[1] not in seen:
                    seen.add(r[1])
                    stk.append(r[1])
                if r[2] not in seen:
                    seen.add(r[2])
                    stk.append(r[2])
        return reach

    def compile_reach(reach):
        r_idx = {u: i for i, u in enumerate(reach)}
        r_rules = []
        for u in reach:
            r = rules[u]
            k = r[0]
            if k == "one":
                r_rules.append((0, 0, 0, 0))
            elif k == "del":
                cids = r[1]
                if len(cids) == 1:
                    r_rules.append((1, r_idx[cids[0]], 0, 0))
                elif len(cids) == 2:
                    r_rules.append((2, r_idx[cids[0]], r_idx[cids[1]], 0))
                elif len(cids) == 3:
                    r_rules.append((3, r_idx[cids[0]], r_idx[cids[1]], r_idx[cids[2]]))
                else:
                    raise RuntimeError(f"Unexpected del arity {len(cids)}")
            elif k == "branch":
                r_rules.append((4, r_idx[r[1]], r_idx[r[2]], 0))
            elif k == "split":
                r_rules.append((5, r_idx[r[1]], r_idx[r[2]], 0))
            else:
                raise RuntimeError(f"Unknown rule kind {k}")
        return r_rules

    def eval_fp(r_rules, x_val, y_init=None, max_it=1200, tol=1e-6):
        R = len(r_rules)
        y = list(y_init) if y_init is not None else [x_val] * R
        for _ in range(max_it):
            md = 0.0
            for s in range(R - 1, -1, -1):
                k, a, b, c = r_rules[s]
                if k == 0:
                    val = x_val
                elif k == 1:
                    val = x_val * y[a]
                elif k == 2:
                    val = x_val * y[a] * y[b]
                elif k == 3:
                    val = x_val * y[a] * y[b] * y[c]
                elif k == 4:
                    val = y[a] + y[b]
                else:
                    val = y[a] * y[b]
                if not math.isfinite(val) or val > 1e6:
                    return None
                d = abs(val - y[s])
                if d > md:
                    md = d
                y[s] = val
            if md < tol:
                return y
        return None

    def compute_sensitivity(r_rules, best_y, x_val, iters=25):
        R = len(r_rules)
        w = [0.0] * R
        w[0] = 1.0
        for _ in range(iters):
            nw = [0.0] * R
            nw[0] += 1.0
            for s in range(R):
                ws = w[s]
                if ws == 0.0:
                    continue
                k, a, b, c = r_rules[s]
                if k == 1:
                    nw[a] += ws * x_val
                elif k == 2:
                    nw[a] += ws * x_val * best_y[b]
                    nw[b] += ws * x_val * best_y[a]
                elif k == 3:
                    nw[a] += ws * x_val * best_y[b] * best_y[c]
                    nw[b] += ws * x_val * best_y[a] * best_y[c]
                    nw[c] += ws * x_val * best_y[a] * best_y[b]
                elif k == 4:
                    nw[a] += ws
                    nw[b] += ws
                elif k == 5:
                    nw[a] += ws * best_y[b]
                    nw[b] += ws * best_y[a]
            mx = max(nw)
            if mx > 0.0:
                inv = 1.0 / mx
                w = [v * inv for v in nw]
        return w

    close_system()
    x_probe = 1.0 / 4.35
    for _ in range(ROUNDS):
        reach = get_reachable()
        r_rules = compile_reach(reach)
        best_y = eval_fp(r_rules, x_probe, max_it=600, tol=1e-5)
        while best_y is None:
            x_probe *= 0.995
            best_y = eval_fp(r_rules, x_probe, max_it=600, tol=1e-5)
        for _ in range(3):
            x_try = x_probe * 1.0025
            yt = eval_fp(r_rules, x_try, best_y, max_it=500, tol=1e-5)
            if yt is not None:
                x_probe = x_try
                best_y = yt
            else:
                break
        w = compute_sensitivity(r_rules, best_y, x_probe, iters=25)
        cands = []
        for i, s in enumerate(reach):
            r = rules[s]
            if (r[0] == "split" or (r[0] == "del" and len(r[1]) >= 2)) and len(states[s][0]) <= MAX_OCC:
                cands.append((w[i] * best_y[i], s))
        cands.sort(reverse=True)
        if not cands:
            break
        for _, s in cands[:EXPAND_PER_ROUND]:
            force_branch.add(s)
            rules[s] = None
        close_system()

    reach = get_reachable()
    r_rules = compile_reach(reach)
    return reach, r_rules, eval_fp


def verify_branch_dag(r_rules):
    """Verify via Kahn's topological sort that all zero-size-drop ('branch') edges form a DAG.

    Returns a bottom-up topological ordering `topo` (children appear before parents along branch edges).
    """
    R = len(r_rules)
    # Edge direction for bottom-up evaluation: child -> parent for every branch rule s -> (a, b)
    parents_of = [[] for _ in range(R)]
    in_deg = [0] * R
    for s, (k, a, b, _) in enumerate(r_rules):
        if k == 4:
            parents_of[a].append(s)
            parents_of[b].append(s)
            in_deg[s] = 2

    q = deque(s for s in range(R) if in_deg[s] == 0)
    topo = []
    while q:
        u = q.popleft()
        topo.append(u)
        for p in parents_of[u]:
            in_deg[p] -= 1
            if in_deg[p] == 0:
                q.append(p)
    if len(topo) != R:
        raise RuntimeError(f"Zero-size-drop branch cycle detected: {len(topo)} != {R}")
    return topo


def verify_series_majorization(r_rules, topo, exact_counts):
    """Verify in exact integer arithmetic that the recurrence series majorizes A(1..7)."""
    R = len(r_rules)
    max_n = len(exact_counts)
    # coeffs[n][s] = [x^n] Y_s(x)
    coeffs = [[0] * R for _ in range(max_n + 1)]
    for n in range(1, max_n + 1):
        cn = coeffs[n]
        for s in topo:
            k, a, b, c = r_rules[s]
            if k == 0:
                cn[s] = 1 if n == 1 else 0
            elif k == 1:
                cn[s] = coeffs[n - 1][a]
            elif k == 2:
                acc = 0
                for i in range(1, n - 1):
                    acc += coeffs[i][a] * coeffs[n - 1 - i][b]
                cn[s] = acc
            elif k == 3:
                acc = 0
                for i in range(1, n - 2):
                    ci = coeffs[i][a]
                    if ci == 0:
                        continue
                    for j in range(1, n - 1 - i):
                        acc += ci * coeffs[j][b] * coeffs[n - 1 - i - j][c]
                cn[s] = acc
            elif k == 4:
                cn[s] = cn[a] + cn[b]
            else:
                acc = 0
                for i in range(1, n):
                    acc += coeffs[i][a] * coeffs[n - i][b]
                cn[s] = acc

    for n, a_n in enumerate(exact_counts, start=1):
        y_n = coeffs[n][0]
        if y_n < a_n:
            raise RuntimeError(f"Series majorization failed at n={n}: Y_0[{n}]={y_n} < A({n})={a_n}")


def verify_exact_supersolution(r_rules, topo, eval_fp, upper_bound):
    """Propose candidate y in float (untrusted), quantize to ints, and certify all inequalities exactly."""
    x_rat = Fraction(1, 1) / upper_bound
    x_num = x_rat.numerator
    x_den = x_rat.denominator
    if x_num <= 0 or x_den <= 0:
        raise RuntimeError(f"Invalid rational x = {x_rat}")

    x_flt = x_num / x_den
    # Propose candidate at x_prop slightly above x_flt so every nonlinear/del rule has strict slack
    x_prop = x_flt * (1.0 + 1e-5)
    y_flt = eval_fp(r_rules, x_prop, max_it=2500, tol=1e-11)
    if y_flt is None:
        raise RuntimeError(f"Floating-point fixed-point iteration did not converge at lambda={upper_bound}")

    S = Y_SCALE
    S2 = S * S
    R = len(r_rules)
    Y = [math.ceil(v * S) for v in y_flt]
    # Polish quantized integers in exact integer arithmetic along topo order until a supersolution holds
    x_den_S = x_den * S
    x_den_S2 = x_den * S2
    for _ in range(25):
        changed = False
        for s in topo:
            k, a, b, c = r_rules[s]
            if k == 0:
                req = (x_num * S + x_den - 1) // x_den
            elif k == 1:
                req = (x_num * Y[a] + x_den - 1) // x_den
            elif k == 2:
                req = (x_num * Y[a] * Y[b] + x_den_S - 1) // x_den_S
            elif k == 3:
                req = (x_num * Y[a] * Y[b] * Y[c] + x_den_S2 - 1) // x_den_S2
            elif k == 4:
                req = Y[a] + Y[b]
            else:
                req = (Y[a] * Y[b] + S - 1) // S
            if req > Y[s]:
                Y[s] = req
                changed = True
        if not changed:
            break
    for s, ys in enumerate(Y):
        if not (isinstance(ys, int) and ys > 0):
            raise RuntimeError(f"Non-positive quantized integer Y[{s}]={ys}")

    # Exact arbitrary-precision integer verification of all R inequalities (zero floats!)
    for s in range(R):
        k, a, b, c = r_rules[s]
        ys = Y[s]
        if k == 0:
            # x <= y_s  <=>  x_num * S <= x_den * Y_s
            lhs = x_num * S
            rhs = x_den * ys
        elif k == 1:
            # x * y_a <= y_s  <=>  x_num * Y_a <= x_den * Y_s
            lhs = x_num * Y[a]
            rhs = x_den * ys
        elif k == 2:
            # x * y_a * y_b <= y_s  <=>  x_num * Y_a * Y_b <= x_den * S * Y_s
            lhs = x_num * Y[a] * Y[b]
            rhs = x_den * S * ys
        elif k == 3:
            # x * y_a * y_b * y_c <= y_s  <=>  x_num * Y_a * Y_b * Y_c <= x_den * S^2 * Y_s
            lhs = x_num * Y[a] * Y[b] * Y[c]
            rhs = x_den * S2 * ys
        elif k == 4:
            # y_a + y_b <= y_s  <=>  Y_a + Y_b <= Y_s
            lhs = Y[a] + Y[b]
            rhs = ys
        elif k == 5:
            # y_a * y_b <= y_s  <=>  Y_a * Y_b <= S * Y_s
            lhs = Y[a] * Y[b]
            rhs = S * ys
        else:
            raise RuntimeError(f"Unknown rule code {k} at state {s}")

        if lhs > rhs:
            raise RuntimeError(f"Exact integer supersolution check failed at state {s} (rule {k}): {lhs} > {rhs}")

    # Double-check well-foundedness was verified on the exact same r_rules
    if len(topo) != R:
        raise RuntimeError(f"Topological order length mismatch: {len(topo)} != {R}")


def main():
    D4_mats = generate_and_verify_D4()
    exact_counts = verify_small_polyomino_counts()
    _, r_rules, eval_fp = build_adaptive_system(D4_mats)
    topo = verify_branch_dag(r_rules)
    verify_series_majorization(r_rules, topo, exact_counts)
    verify_exact_supersolution(r_rules, topo, eval_fp, UPPER_BOUND)

    if not (LOWER_BOUND < UPPER_BOUND):
        raise RuntimeError(f"Invalid interval: {LOWER_BOUND} >= {UPPER_BOUND}")

    lo_str = str(LOWER_BOUND.numerator) if LOWER_BOUND.denominator == 1 else f"{LOWER_BOUND.numerator}/{LOWER_BOUND.denominator}"
    hi_str = str(UPPER_BOUND.numerator) if UPPER_BOUND.denominator == 1 else f"{UPPER_BOUND.numerator}/{UPPER_BOUND.denominator}"
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
