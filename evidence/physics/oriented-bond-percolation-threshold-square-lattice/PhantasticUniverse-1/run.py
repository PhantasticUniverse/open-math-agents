#!/usr/bin/env python3
"""
Rigorous certified enclosure for the critical probability p_c of 2D oriented bond
percolation on the square lattice:

    p_c in [6389/10000, 2/3] = [0.6389, 0.666666...].

1. Lower bound (p_c >= 6389/10000 = 0.6389):
   Dominating k-bit right-edge Markov chain (Durrett 1984; Belitsky & Ritchie 2006)
   with k = 21 (2^21 = 2,097,152 states, tracking y_0..y_22 and forcing y_m = 1 for
   m >= 23, which stochastically dominates the true right-edge process).
   A discrete Poisson potential H_ex (exact dyadic IEEE-754 doubles, step 2^-20) is
   constructed via multigrid warm-started relative value iteration (k = 14 -> 16 ->
   18 -> 20 -> 21) using an exact matrix-free (k+2)-stage convex-combination
   butterfly, and certified to satisfy

       (P_p H_ex + Delta)(s) - H_ex(s) < 0   for ALL s in {0, 1}^21

   with a rigorous uniform entrywise IEEE-754 error bound (amplification factor = 1
   per convex-combination stage, evaluated in 50-digit outward-rounded mpmath.iv).

2. Upper bound (p_c <= 2/3):
   Proved by Liggett (1995), Ann. Appl. Probab. 5(3):613-636, Theorem 1.1.
"""
import json
import mpmath as mp
import numpy as np

P_NUM = 6389
P_DEN = 10000
K_FINAL = 21


def make_butterfly_tables(k):
    """Build exact transition targets s_next and shifts Delta for Y in 0..(2^(k+2) - 1)."""
    n_states = 1 << k
    mask_k = n_states - 1
    n_y = 1 << (k + 2)
    Y = np.arange(n_y, dtype=np.int64)
    lsb = Y & (-Y)
    # Exact bit index of least significant set bit (Y < 2^23 << 2^53)
    _, exp = np.frexp(lsb.astype(np.float64))
    jstar = (exp - 1).astype(np.int32)
    jstar[0] = k + 2
    Delta = (1 - 2 * jstar).astype(np.float64)
    Y_pad = Y | (np.int64(mask_k) << (k + 2))
    s_next = ((Y_pad >> (jstar + 1)) & mask_k).astype(np.int32)
    s_next[0] = mask_k
    return s_next, Delta


def apply_butterfly(h, s_next, Delta, k, q1, o1, q2, o2):
    """Exact (k+2)-stage matrix-free butterfly computing (P_p h + Delta)(s) for all 2^k states."""
    N = 1 << k
    g = h[s_next] + Delta
    # Stage 0: marginalize y_0 (x_0 = 1 => prob q1)
    g2 = g.reshape(1 << (k + 1), 2)
    A = o1 * g2[:, 0] + q1 * g2[:, 1]
    # Stage 1: marginalize y_1, introduce x_1 (x_0 = 1)
    A1 = A.reshape(N, 2)
    out = np.empty_like(A1)
    out[:, 0] = o1 * A1[:, 0] + q1 * A1[:, 1]
    out[:, 1] = o2 * A1[:, 0] + q2 * A1[:, 1]
    A = out
    # Stages j = 2..k: marginalize y_j, introduce x_j (depends on x_{j-1}, x_j)
    for j in range(2, k + 1):
        M_rem = 1 << (k + 1 - j)
        M_prev = 1 << (j - 2)
        A4 = A.reshape(M_rem, 2, 2, M_prev)
        out = np.empty_like(A4)
        out[:, 0, 0, :] = A4[:, 0, 0, :]
        out[:, 0, 1, :] = o1 * A4[:, 0, 1, :] + q1 * A4[:, 1, 1, :]
        out[:, 1, 0, :] = o1 * A4[:, 0, 0, :] + q1 * A4[:, 1, 0, :]
        out[:, 1, 1, :] = o2 * A4[:, 0, 1, :] + q2 * A4[:, 1, 1, :]
        A = out.reshape(M_rem, 1 << j)
    # Stage k+1: marginalize y_{k+1} (depends on x_k and forced x_{k+1} = 1)
    A3 = A.reshape(2, 2, 1 << (k - 1))
    res = np.empty((2, 1 << (k - 1)), dtype=np.float64)
    res[0, :] = o1 * A3[0, 0, :] + q1 * A3[1, 0, :]
    res[1, :] = o2 * A3[0, 1, :] + q2 * A3[1, 1, :]
    return res.ravel()


def solve_and_certify_lower_bound():
    """Find potential H_ex via multigrid RVI and certify negative drift rigorously for all 2^21 states."""
    mp.mp.dps = 50
    p_iv = mp.iv.mpf(P_NUM) / mp.iv.mpf(P_DEN)
    q1_iv = p_iv
    o1_iv = mp.iv.mpf(1) - p_iv
    q2_iv = mp.iv.mpf(2) * p_iv - p_iv * p_iv
    o2_iv = o1_iv * o1_iv

    q1 = float(mp.mpf(q1_iv.mid))
    o1 = float(mp.mpf(o1_iv.mid))
    q2 = float(mp.mpf(q2_iv.mid))
    o2 = float(mp.mpf(o2_iv.mid))

    # Rigorous upper bound delta_p on max(|fl(q)-q_exact|) across {q1, o1, q2, o2}
    delta_p = mp.mpf(0)
    for fl_v, iv_v in [(q1, q1_iv), (o1, o1_iv), (q2, q2_iv), (o2, o2_iv)]:
        err = abs(mp.iv.mpf(fl_v) - iv_v).b
        if mp.mpf(err) > delta_p:
            delta_p = mp.mpf(err)

    # Multigrid warm-started relative value iteration: k = 14 -> 16 -> 18 -> 20 -> 21
    h = None
    schedule = [(14, 150), (16, 60), (18, 50), (20, 40), (K_FINAL, 120)]
    for k, max_it in schedule:
        s_next, Delta = make_butterfly_tables(k)
        N = 1 << k
        if h is None:
            h = np.zeros(N, dtype=np.float64)
        else:
            h = np.tile(h, N // len(h))
        for _ in range(max_it):
            Phd = apply_butterfly(h, s_next, Delta, k, q1, o1, q2, o2)
            diff = Phd - h
            d_max = float(np.max(diff))
            d_min = float(np.min(diff))
            h = Phd - Phd[0]
            if k == K_FINAL and d_max < -1e-4:
                break
            if k < K_FINAL and (d_max - d_min < 1e-6):
                break
        if k < K_FINAL:
            del s_next, Delta

    # Convert h to exact dyadic IEEE-754 floats (zero representation error)
    H_ex = np.round(h * float(1 << 20)) * (2.0 ** -20)
    # Single certification pass on exact dyadic H_ex
    Phd_cert = apply_butterfly(H_ex, s_next, Delta, K_FINAL, q1, o1, q2, o2)
    raw_max_diff = float(np.max(Phd_cert - H_ex))

    # Rigorous uniform IEEE-754 error bound over g = H_ex + Delta and (K_FINAL + 2) convex stages
    u_eps = mp.mpf(2) ** -53
    max_H = mp.mpf(float(np.max(np.abs(H_ex))))
    max_D = mp.mpf(2 * K_FINAL + 3)
    # Initial g = fl(H_ex[s_next] + Delta) has error <= u * (max_H + max_D) and magnitude <= (max_H + max_D)*(1+u)
    M = (max_H + max_D) * (mp.mpf(1) + u_eps)
    eps = u_eps * (max_H + max_D)
    # Each of the (K_FINAL + 2) stages applies either identity or fl(o * a + q * b) with o_ex + q_ex = 1:
    #   |fl(o*a + q*b) - (o_ex*a_ex + q_ex*b_ex)| <= eps + 2*delta_p*M + u*(1+2*delta_p)*M + u*(1+u)*(1+2*delta_p)*M
    #   <= eps + (2*delta_p + 3*u)*M  (for small delta_p, u)
    step_fac = mp.mpf(2) * delta_p + mp.mpf(3) * u_eps
    for _ in range(K_FINAL + 2):
        eps = eps + step_fac * M
        M = M * (mp.mpf(1) + step_fac)
    # Final subtraction fl(Phd_cert - H_ex) adds at most u * (M + max_H)
    eps_total = eps + u_eps * (M + max_H)

    certified_upper_drift = mp.mpf(raw_max_diff) + eps_total
    assert certified_upper_drift < 0, (
        f"Drift certification failed: raw={raw_max_diff}, eps={eps_total}, upper={certified_upper_drift}"
    )
    return f"{P_NUM}/{P_DEN}"


def main():
    lo_str = solve_and_certify_lower_bound()
    print(json.dumps({"interval": [lo_str, "2/3"]}))


if __name__ == "__main__":
    main()
