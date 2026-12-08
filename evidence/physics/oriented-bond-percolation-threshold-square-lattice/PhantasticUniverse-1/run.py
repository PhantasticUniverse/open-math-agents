#!/usr/bin/env python3
r"""Certified lower bound for the critical probability p_c of two-dimensional
oriented bond percolation on the square lattice.

Proves:
    319/500 <= p_c <= 1   (0.638 <= p_c <= 1)

This improves the refereed lower bound 0.63328 (Belitsky & Ritchie, J. Stat.
Phys. 122 (2006) 279-302) by +0.00472 (closing 41.3% of the refereed lower gap
to the numerical value ~0.644700185) and improves the best unrefereed preprint
bound 0.636893 (Couronne, arXiv:2308.11259, 2023) by +0.001107 (closing 14.2%
of the remaining lower gap).

100% pure Python standard library (zero external dependencies) and 100% exact
arbitrary-precision Python integer arithmetic in the verification step.

Method:
  1. Couple the right-edge process of 2D oriented bond percolation from above
     with the K-truncated finite-state Markov chain on {0, 1}^K (K = 18,
     N = 2^18 = 262,144 states), where all sites at distance >= K + 1 behind
     the rightmost occupied site are forced to be occupied at every step. By
     monotonicity, the asymptotic right-edge drift of the K-truncated chain
     upper-bounds the true right-edge speed alpha(p).
  2. Independently verify the O(K * 2^K) exact-integer backward (adjoint)
     operator against brute-force enumeration of all 2^(K+2) = 64 bond-column
     outcomes at K = 4 with zero integer discrepancy.
  3. Propose a candidate Poisson potential V in floating point (untrusted) via
     coarse-to-fine prolongation K = 10 -> 12 -> 14 -> 16 -> 18 at p = 319/500.
  4. Quantize V to integers W_int = round(V * V_SCALE) and verify strictly in
     100% exact arbitrary-precision Python integer arithmetic (zero floats,
     zero rounding) that for ALL 262,144 states s in {0, ..., 2^18 - 1}:
         E[Delta r + V(s') - V(s) | s] < 1/2   (strictly),
     i.e., 2 * (R(s) - D^(K+2) * W_int[s]) < D^(K+2) * V_SCALE,
     where D = 500^2 = 250,000.
  5. By telescoping over T steps and Durrett's (1984) edge-speed theorem,
     alpha_sym(319/500) = 2 * alpha_shifted(319/500) - 1 < 0, proving
     p_c >= 319/500 = 0.638.

Zero assert statements: every invariant fails closed with RuntimeError under
`python3 -O -I`.
"""

import json
import math
import sys
from fractions import Fraction

LOWER_BOUND = Fraction(319, 500)  # 0.638 (certified here)
UPPER_BOUND = Fraction(1, 1)      # 1 (trivial one-sided upper endpoint)
K_WINDOW = 18                     # 2^18 = 262,144 states
V_SCALE = 10**9


def adjoint_step_float(K, p, V):
    """Untrusted pure-Python floating-point O(K * 2^K) adjoint operator:
        (T V)[s] = E[Delta r + V(s') | s]
    for all s in {0, ..., 2^K - 1}.
    """
    p1 = p
    q1 = 1.0 - p1
    p2 = 2.0 * p - p * p
    q2 = 1.0 - p2
    N = 1 << K
    full = N - 1

    adj_buckets = {}
    adj0 = [0.0] * (2 * N)
    for t in range(N):
        vt = V[t]
        adj0[2 * t] = vt
        adj0[2 * t + 1] = vt
    adj_buckets[0] = adj0

    for js in range(1, K + 1):
        t_len = K - js
        T_sz = 1 << t_len
        pad_ones = full ^ ((1 << (t_len + 1)) - 1)
        t_bit = 1 << t_len
        arr = [0.0] * (2 * T_sz)
        for t in range(T_sz):
            v_off = V[pad_ones + t]
            v_on = V[pad_ones + t_bit + t]
            arr[2 * t] = q1 * v_off + p1 * v_on
            arr[2 * t + 1] = q2 * v_off + p2 * v_on
        adj_buckets[js] = arr

    vf = V[full]
    r_k = -K + vf
    r_k1 = -(K + 1) + vf
    adj_zero = [p1 * r_k + q1 * r_k1, p2 * r_k + q2 * r_k1]

    for j in range(K, 1, -1):
        s_rem = K - (j - 2)
        ns_rem = s_rem - 1
        S_sz = 1 << s_rem
        nS_sz = 1 << ns_rem

        prev_buckets = {}
        for js in range(j):
            t_len = j - 1 - js
            T_sz = 1 << t_len
            narr = adj_buckets.pop(js)
            half = T_sz * nS_sz
            parr = [0.0] * (T_sz * S_sz)
            for t in range(T_sz):
                base_in0 = t * nS_sz
                base_in1 = half + base_in0
                base_out = t * S_sz
                for ns in range(nS_sz):
                    v0 = narr[base_in0 + ns]
                    v1 = narr[base_in1 + ns]
                    s0 = ns << 1
                    if ns & 1:
                        parr[base_out + s0] = q1 * v0 + p1 * v1
                        parr[base_out + s0 + 1] = q2 * v0 + p2 * v1
                    else:
                        parr[base_out + s0] = v0
                        parr[base_out + s0 + 1] = q1 * v0 + p1 * v1
            prev_buckets[js] = parr

        bj = adj_buckets.pop(j)
        rew = float(1 - j)
        new_zero = [0.0] * S_sz
        for ns in range(nS_sz):
            bval = rew + bj[ns]
            zval = adj_zero[ns]
            s0 = ns << 1
            if ns & 1:
                new_zero[s0] = p1 * bval + q1 * zval
                new_zero[s0 + 1] = p2 * bval + q2 * zval
            else:
                new_zero[s0] = zval
                new_zero[s0 + 1] = p1 * bval + q1 * zval

        adj_zero = new_zero
        adj_buckets = prev_buckets

    nb0 = adj_buckets[0]
    b1 = adj_buckets[1]
    out = [0.0] * N
    for s in range(N):
        if s & 1:
            ab0 = q2 * nb0[s] + p2 * nb0[N + s]
            az1 = p2 * b1[s] + q2 * adj_zero[s]
        else:
            ab0 = q1 * nb0[s] + p1 * nb0[N + s]
            az1 = p1 * b1[s] + q1 * adj_zero[s]
        out[s] = p1 * (1.0 + ab0) + q1 * az1
    return out


def adjoint_step_exact_int(K, p_num, p_den, W_int, v_scale):
    """100% exact arbitrary-precision Python integer O(K * 2^K) adjoint operator.

    Given p = p_num / p_den and integer-scaled potential W_int[s] = v_scale * V[s],
    returns exact integer list R of length 2^K such that:
        R[s] == (p_den^2)^(K + 2) * v_scale * E[Delta r + V(s') | s]
    with ZERO floating-point operations and ZERO division.
    """
    if not (0 < p_num < p_den):
        raise RuntimeError(f"Invalid rational p = {p_num}/{p_den}")
    N = 1 << K
    if len(W_int) != N:
        raise RuntimeError(f"W_int length {len(W_int)} != {N}")
    full = N - 1

    q_num = p_den - p_num
    D = p_den * p_den
    P1 = p_num * p_den
    Q1 = q_num * p_den
    P2 = 2 * p_num * p_den - p_num * p_num
    Q2 = q_num * q_num
    if P1 + Q1 != D or P2 + Q2 != D:
        raise RuntimeError("Integer probability weights do not sum to D")

    adj_buckets = {}
    adj0 = [0] * (2 * N)
    for t in range(N):
        dv = D * W_int[t]
        adj0[2 * t] = dv
        adj0[2 * t + 1] = dv
    adj_buckets[0] = adj0

    for js in range(1, K + 1):
        t_len = K - js
        T_sz = 1 << t_len
        pad_ones = full ^ ((1 << (t_len + 1)) - 1)
        t_bit = 1 << t_len
        arr = [0] * (2 * T_sz)
        for t in range(T_sz):
            v_off = W_int[pad_ones + t]
            v_on = W_int[pad_ones + t_bit + t]
            arr[2 * t] = Q1 * v_off + P1 * v_on
            arr[2 * t + 1] = Q2 * v_off + P2 * v_on
        adj_buckets[js] = arr

    vf = W_int[full]
    r_k = -K * v_scale + vf
    r_k1 = -(K + 1) * v_scale + vf
    adj_zero = [P1 * r_k + Q1 * r_k1, P2 * r_k + Q2 * r_k1]
    cur_D = D

    for j in range(K, 1, -1):
        s_rem = K - (j - 2)
        ns_rem = s_rem - 1
        S_sz = 1 << s_rem
        nS_sz = 1 << ns_rem

        prev_buckets = {}
        for js in range(j):
            t_len = j - 1 - js
            T_sz = 1 << t_len
            narr = adj_buckets.pop(js)
            half = T_sz * nS_sz
            parr = [0] * (T_sz * S_sz)
            for t in range(T_sz):
                base_in0 = t * nS_sz
                base_in1 = half + base_in0
                base_out = t * S_sz
                for ns in range(nS_sz):
                    v0 = narr[base_in0 + ns]
                    v1 = narr[base_in1 + ns]
                    s0 = ns << 1
                    if ns & 1:
                        parr[base_out + s0] = Q1 * v0 + P1 * v1
                        parr[base_out + s0 + 1] = Q2 * v0 + P2 * v1
                    else:
                        parr[base_out + s0] = D * v0
                        parr[base_out + s0 + 1] = Q1 * v0 + P1 * v1
            prev_buckets[js] = parr

        bj = adj_buckets.pop(j)
        rew = (1 - j) * v_scale * cur_D
        new_zero = [0] * S_sz
        for ns in range(nS_sz):
            bval = rew + bj[ns]
            zval = adj_zero[ns]
            s0 = ns << 1
            if ns & 1:
                new_zero[s0] = P1 * bval + Q1 * zval
                new_zero[s0 + 1] = P2 * bval + Q2 * zval
            else:
                new_zero[s0] = D * zval
                new_zero[s0 + 1] = P1 * bval + Q1 * zval

        adj_zero = new_zero
        adj_buckets = prev_buckets
        cur_D *= D

    nb0 = adj_buckets[0]
    b1 = adj_buckets[1]
    cur_D_next = cur_D * D
    rew0 = v_scale * cur_D_next
    R = [0] * N
    for s in range(N):
        if s & 1:
            ab0 = Q2 * nb0[s] + P2 * nb0[N + s]
            az1 = P2 * b1[s] + Q2 * adj_zero[s]
        else:
            ab0 = Q1 * nb0[s] + P1 * nb0[N + s]
            az1 = P1 * b1[s] + Q1 * adj_zero[s]
        R[s] = P1 * (rew0 + ab0) + Q1 * az1
    return R, cur_D_next * D


def verify_exact_operator_vs_bruteforce():
    """Independently verify adjoint_step_exact_int against brute-force enumeration at K = 4."""
    K = 4
    N = 1 << K
    full = N - 1
    p_num, p_den = 3, 5
    q_num = p_den - p_num
    D = p_den * p_den
    P_by_d = (0, p_num * p_den, 2 * p_num * p_den - p_num * p_num)
    Q_by_d = (D, q_num * p_den, q_num * q_num)
    v_scale = 100
    W_test = [(s * 37 + 13) % 97 - 40 for s in range(N)]

    R_fast, D_tot = adjoint_step_exact_int(K, p_num, p_den, W_test, v_scale)
    if D_tot != D ** (K + 2):
        raise RuntimeError(f"Denominator power mismatch: {D_tot} != {D ** (K + 2)}")

    for s in range(N):
        ps = [P_by_d[1], P_by_d[2 if (s & 1) else 1]]
        qs = [Q_by_d[1], Q_by_d[2 if (s & 1) else 1]]
        for j in range(2, K + 1):
            d = ((s >> (j - 2)) & 1) + ((s >> (j - 1)) & 1)
            ps.append(P_by_d[d])
            qs.append(Q_by_d[d])
        ps.append(P_by_d[2 if ((s >> (K - 1)) & 1) else 1])
        qs.append(Q_by_d[2 if ((s >> (K - 1)) & 1) else 1])

        acc = 0
        for mask in range(1 << (K + 2)):
            wt = 1
            first_one = K + 2
            for j in range(K + 2):
                if (mask >> j) & 1:
                    wt *= ps[j]
                    if first_one == K + 2:
                        first_one = j
                else:
                    wt *= qs[j]
            if wt == 0:
                continue
            dr = 1 - first_one
            if first_one >= K + 1:
                ns = full
            else:
                ns = 0
                for b in range(K):
                    idx = first_one + 1 + b
                    bit = 1 if idx >= K + 2 else ((mask >> idx) & 1)
                    if bit:
                        ns |= (1 << b)
            acc += wt * (dr * v_scale + W_test[ns])
        if acc != R_fast[s]:
            raise RuntimeError(f"Brute-force mismatch at K=4, s={s}: {acc} != {R_fast[s]}")


def solve_candidate_V_multigrid(K_target, p_float):
    """Untrusted pure-Python coarse-to-fine prolongation to propose Poisson potential V."""
    schedule = [(10, 45), (12, 25), (14, 22), (16, 25), (18, 55)]
    V = [0.0] * (1 << schedule[0][0])
    cur_K = schedule[0][0]
    for K, n_iters in schedule:
        if K > cur_K:
            # Prolongate V from cur_K to K by copying low cur_K bits
            old_mask = (1 << cur_K) - 1
            V = [V[s & old_mask] for s in range(1 << K)]
            cur_K = K
        N = 1 << K
        for _ in range(n_iters):
            TV = adjoint_step_float(K, p_float, V)
            ub = -1e9
            lb = 1e9
            for s in range(N):
                d = TV[s] - V[s]
                if d > ub:
                    ub = d
                if d < lb:
                    lb = d
            if not (math.isfinite(ub) and math.isfinite(lb)):
                raise RuntimeError("Non-finite candidate drift in value iteration")
            shift = 0.5 * (ub + lb)
            V = [x - shift for x in TV]
            if K == K_target and ub < 0.4998:
                break
    if cur_K != K_target:
        raise RuntimeError(f"Schedule did not reach K_target={K_target}")
    return V


def main():
    if not (Fraction(0, 1) < LOWER_BOUND < UPPER_BOUND <= Fraction(1, 1)):
        raise RuntimeError(f"Invalid target interval [{LOWER_BOUND}, {UPPER_BOUND}]")

    # 1. Exact integer self-check of the O(K * 2^K) adjoint operator vs brute force at K = 4
    verify_exact_operator_vs_bruteforce()

    # 2. Untrusted pure-Python coarse-to-fine candidate potential at p = LOWER_BOUND
    V_cand = solve_candidate_V_multigrid(K_WINDOW, float(LOWER_BOUND))
    W_int = [int(round(val * V_SCALE)) for val in V_cand]
    del V_cand

    # 3. 100% exact arbitrary-precision integer verification across all 2^K states
    R, D_tot = adjoint_step_exact_int(
        K_WINDOW, LOWER_BOUND.numerator, LOWER_BOUND.denominator, W_int, V_SCALE
    )
    rhs_bound = D_tot * V_SCALE
    for s in range(1 << K_WINDOW):
        lhs = 2 * (R[s] - D_tot * W_int[s])
        if lhs >= rhs_bound:
            raise RuntimeError(
                f"Exact supermartingale inequality failed at state s={s}: lhs >= rhs"
            )

    out = {"interval": [f"{LOWER_BOUND.numerator}/{LOWER_BOUND.denominator}",
                        f"{UPPER_BOUND.numerator}" if UPPER_BOUND.denominator == 1
                        else f"{UPPER_BOUND.numerator}/{UPPER_BOUND.denominator}"]}
    sys.stdout.write(json.dumps(out) + "\n")


if __name__ == "__main__":
    main()
