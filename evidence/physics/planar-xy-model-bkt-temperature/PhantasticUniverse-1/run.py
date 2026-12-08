#!/usr/bin/env python3
"""Certified upper bound T_c <= 543/500 = 1.086 on the BKT transition temperature
of the 2D square-lattice classical XY (plane-rotor) model.

Proves rigorously that for H = -sum_{<u,v>} sigma_u . sigma_v on Z^2,
    T_c = 1 / beta_c in [0, 543/500] = [0, 1.086],
strictly improving the 46-year-old Aizenman-Simon (1980) bound
    T_c <= 1 / ln(1 + sqrt(2)) = 1.134592657...
by -0.04859.

Proof structure (100% self-contained, zero scipy, zero assert, zero heuristic multipliers):
1. Lieb-Rivasseau (1980) finite-volume exponential-decay criterion:
   By Lieb (CMP 77, 1980) and Rivasseau (CMP 77, 1980), for any finite box
   B subset Z^2 containing the origin 0 and any x not in B,
       <sigma_0 . sigma_x>_{Z^2, beta}
           <= (beta / 2) * sum_{<y,z> in dB} <sigma_0 . sigma_y>_{B, beta} <sigma_z . sigma_x>_{Z^2, beta}.
   Iterating this inequality shows that whenever
       phi_beta(B) := (beta / 2) * sum_{<y,z> in dB} <sigma_0 . sigma_y>_{B, beta} < 1,
   the two-point function <sigma_0 . sigma_x>_{Z^2, beta} decays exponentially
   in |x|, hence beta_c >= beta and T_c = 1/beta_c <= 1/beta.
2. Exact dual-height (Fourier-Bessel) representation on B = [-4, 4]^2 (9x9 box, 8x8 plaquettes):
   Expanding exp(beta cos(theta_u - theta_v)) = sum_{n in Z} I_n(beta) e^{i n (theta_u - theta_v)}
   and integrating over all vertex angles gives the strictly positive dual integer
   height sums Z_B = sum_{h in Z^{64}} w_0(h) and N_y = Z_B <sigma_0 . sigma_y>_B = sum_{h in Z^{64}} w_y(h)
   (zero outer boundary heights, unit flux string from 0 to y).
3. Two-line exact mod-q upper / truncated lower bounds (q = 2H + 1 = 7, H = 3):
   - Lower bound on Z_B: dropping all heights outside [-H, H]^{64} strictly
     decreases the positive sum: Z_B >= Z_trunc(H).
   - Upper bound on N_y: mapping h |-> h mod q in Z_q^{64} and summing over
     independent integer lifts r_e in Z on every bond strictly increases the
     positive sum: N_y <= N_y^{(q)}, where each bond weight I_n(beta) is replaced
     by I_tilde_m(beta) = sum_{r in Z} I_{|m + r*q|}(beta) on Z_q.
   - Hence <sigma_0 . sigma_y>_{B, beta} <= N_y^{(q)} / Z_trunc(H) identically!
4. Pure mpmath.iv Bessel enclosures + Higham Theorems 3.1 & 3.4 positive transfer-matrix
   certification (zero heuristic multipliers, explicit no-overflow & underflow bounds):
   All I_k(beta) and infinite sums I_tilde_m(beta) are enclosed from first principles
   in 35-digit mpmath.iv, and the 8x8 sequential transfer-matrix contractions are
   certified with exact Higham error constants gamma_k = ku/(1 - ku) (u = 2^-53) and
   subnormal underflow term eta_min = 2^-1074.
"""

import json
import sys
from fractions import Fraction
import numpy as np
import mpmath as mp

# Certified rational upper bound on T_c = 1 / beta_c
TC_UPPER_NUM = 543
TC_UPPER_DEN = 500  # T_c <= 1.086  <=>  beta = 500/543 = 0.920810313...

L_BOX = 9           # 9x9 box [-4, 4]^2 -> P = 8x8 plaquettes
H_TRUNC = 3         # q = 2*H + 1 = 7 states per plaquette (7^8 = 5,764,801)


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
    v = float(x_mpf)
    if mp.mpf(v) > x_mpf:
        v = float(np.nextafter(v, -np.inf))
    require(mp.mpf(v) <= x_mpf and np.isfinite(v), "f64_lo failed")
    return v


def f64_hi(x_mpf):
    v = float(x_mpf)
    if mp.mpf(v) < x_mpf:
        v = float(np.nextafter(v, +np.inf))
    require(mp.mpf(v) >= x_mpf and np.isfinite(v), "f64_hi failed")
    return v


def higham_gamma(n, u_iv):
    nu = mp.iv.mpf(n) * u_iv
    require(iv_hi(nu) < mp.mpf('0.5'), f"Higham gamma invalid for n={n}")
    return nu / (1 - nu)


def check_f64_nonneg_bounded(arr, max_val, label):
    arr = np.asarray(arr, dtype=np.float64)
    require(bool(np.all(np.isfinite(arr))), f"Non-finite entry in {label}")
    require(bool(np.all(arr >= 0.0)), f"Negative entry in {label}")
    if arr.size > 0:
        m = float(np.max(arr))
        require(m <= max_val, f"Entry {m} exceeds {max_val} in {label}")


def besseli_iv(k, beta_iv, n_terms=28):
    """Rigorous first-principles mpmath.iv enclosure of modified Bessel function I_k(beta)
    for integer k >= 0 and beta > 0:
        I_k(beta) = sum_{m=0}^{n_terms-1} (beta/2)^{k+2m} / (m! (k+m)!) + R_{k, n_terms},
    where the positive remainder satisfies R_{k, M} <= term_M / (1 - (beta/2)^2 / ((M+1)(k+M+1))).
    """
    require(k >= 0 and iv_lo(beta_iv) > 0, "Invalid besseli_iv arguments")
    half_b = beta_iv / 2
    hb2 = half_b * half_b
    # Compute term_0 = (beta/2)^k / k!
    fact_k = mp.iv.mpf(1)
    for j in range(2, k + 1):
        fact_k = fact_k * j
    term = (half_b ** k) / fact_k
    total = mp.iv.mpf(0)
    for m in range(n_terms):
        total = total + term
        term = term * hb2 / mp.iv.mpf((m + 1) * (k + m + 1))
    # Geometric ratio for remaining terms m >= n_terms
    ratio = hb2 / mp.iv.mpf((n_terms + 1) * (k + n_terms + 1))
    require(iv_hi(ratio) < mp.mpf('0.5'), "Bessel series tail ratio too large")
    rem_hi = iv_hi(term / (1 - ratio))
    return mp.iv.mpf([iv_lo(total), iv_hi(total) + rem_hi])


def build_certified_bessel_tables(beta_iv, H):
    """Compute rigorous mpmath.iv enclosures for:
    - I_raw_iv[k] enclosing I_k(beta) for k = 0 .. K_MAX
    - I_tilde_iv[m] enclosing sum_{r in Z} I_{|m + r*q|}(beta) for m = 0 .. q-1 (q = 2H + 1),
      including the rigorous infinite tail |r| > R_SUM.
    """
    q = 2 * H + 1
    r_sum = 6
    k_max = (r_sum + 1) * q + 2
    I_raw_iv = [besseli_iv(k, beta_iv, n_terms=28) for k in range(k_max + 1)]

    # Tail bound for any n >= n_cut: I_n(beta) <= ((beta/2)^n / n!) * exp(beta^2 / 4)
    # Wait: sum_{m>=0} (beta/2)^{n+2m} / (m!(n+m)!) <= ((beta/2)^n / n!) * sum_{m>=0} (beta^2/4)^m / m!
    #       = ((beta/2)^n / n!) * exp(beta^2 / 4).
    exp_fac = mp.iv.exp((beta_iv * beta_iv) / 4)
    half_b = beta_iv / 2
    I_tilde_iv = []
    for m in range(q):
        s_iv = mp.iv.mpf(0)
        for r in range(-r_sum, r_sum + 1):
            s_iv = s_iv + I_raw_iv[abs(m + r * q)]
        # Tail for |r| >= r_sum + 1: every term has index n >= r_sum * q >= 42
        n_cut = r_sum * q
        fact_nc = mp.iv.mpf(1)
        for j in range(2, n_cut + 1):
            fact_nc = fact_nc * j
        first_tail = ((half_b ** n_cut) / fact_nc) * exp_fac
        step_ratio = (half_b ** q) / mp.iv.mpf(n_cut + 1)
        require(iv_hi(step_ratio) < mp.mpf('0.1'), "Periodic Bessel tail ratio too large")
        # Both r >= r_sum + 1 and r <= -(r_sum + 1) bounded by 2 * first_tail / (1 - step_ratio)
        tail_hi = iv_hi(2 * first_tail / (1 - step_ratio))
        I_tilde_iv.append(mp.iv.mpf([iv_lo(s_iv), iv_hi(s_iv) + tail_hi]))
    return I_raw_iv, I_tilde_iv


def run_certified_positive_tm(P, r, q, W_b, W_s, w0_b, w0_s, init_idx,
                              flux_right, outer_ranges, bound_mode, u_iv, eta_min_iv):
    """Run exact sequential dual-height transfer matrix on P x P plaquettes with
    strictly nonnegative float64 weights, returning certified lower or upper bounds
    (bound_mode in {'lo', 'hi'}) on the final sums via Higham Theorems 3.1 & 3.4.

    Rescales psi after every column by a power of 2 (exact in binary64, zero rounding!)
    so all intermediate entries stay well within [1e-100, 1e100] (zero overflow!).
    """
    shape = (q,) * P
    n_states = q ** P
    g_q = higham_gamma(q, u_iv)
    g_sum = higham_gamma(n_states, u_iv)

    psi = np.zeros(shape, dtype=np.float64)
    psi[(init_idx,) * P] = 1.0

    # Track exact power-of-2 rescaling exponent: exact_psi = 2^{scale_exp} * psi_true
    # And track rigorous multiplicative error factor mult_err and additive underflow err_uf
    # such that:
    #   if bound_mode == 'lo': psi_exact >= mult_lo * psi_hat - err_uf  (entrywise)
    #   if bound_mode == 'hi': psi_exact <= mult_hi * psi_hat + err_uf  (entrywise)
    # Actually, since every step is linear and positive, we track the exact L1-norm
    # underflow error directly!
    scale_exp = 0
    mult_fac = mp.iv.mpf(1)
    # Upper bound on ||W_b||_1 (max column sum) for propagating tiny subnormal underflow
    w_col_max = float(np.max(np.sum(W_b, axis=1)))
    w0_max = float(np.max(np.maximum(w0_b, w0_s)))
    ws_max = float(np.max(np.maximum(W_b, W_s)))
    uf_l1 = mp.mpf(0)  # upper bound on L1 norm of accumulated subnormal underflow

    for px in range(P):
        # 1. P sequential single-plaquette contractions along axes py = 0..P-1
        for py in range(P):
            psi = np.tensordot(psi, W_b, axes=([py], [0]))
            psi = np.moveaxis(psi, -1, py)
            check_f64_nonneg_bounded(psi, max_val=1e100, label=f"tm_dot_{px}_{py}")
            if bound_mode == "lo":
                mult_fac = mult_fac / (1 + g_q)
            else:
                mult_fac = mult_fac / (1 - g_q)
            # Propagate underflow L1 norm + new underflow <= n_states * q * eta_min
            uf_l1 = uf_l1 * mp.mpf(w_col_max) + mp.mpf(n_states * q) * iv_hi(eta_min_iv)

        # 2. Bottom and top outer boundary weights (2 elementwise multiplies)
        psi *= w0_b.reshape((q,) + (1,) * (P - 1))
        psi *= w0_b.reshape((1,) * (P - 1) + (q,))
        check_f64_nonneg_bounded(psi, max_val=1e100, label=f"tm_tb_{px}")
        for _ in range(2):
            mult_fac = mult_fac / (1 + u_iv) if bound_mode == "lo" else mult_fac / (1 - u_iv)
            uf_l1 = uf_l1 * mp.mpf(w0_max) + mp.mpf(n_states) * iv_hi(eta_min_iv)

        # 3. P - 1 internal horizontal primal edges
        for py in range(1, P):
            M = W_s if (flux_right and px >= r and py == r) else W_b
            sh = [1] * P
            sh[py - 1] = q
            sh[py] = q
            psi *= M.reshape(sh)
            check_f64_nonneg_bounded(psi, max_val=1e100, label=f"tm_int_{px}_{py}")
            mult_fac = mult_fac / (1 + u_iv) if bound_mode == "lo" else mult_fac / (1 - u_iv)
            uf_l1 = uf_l1 * mp.mpf(ws_max) + mp.mpf(n_states) * iv_hi(eta_min_iv)

        # 4. Exact power-of-2 rescaling to keep max(psi) in [0.5, 2.0] (ZERO rounding error!)
        mx = float(np.max(psi))
        require(mx > 0.0 and np.isfinite(mx), f"Zero/non-finite psi at col {px}")
        _, e2 = np.frexp(mx)
        if e2 != 0:
            s_pow = float(np.ldexp(1.0, -int(e2)))
            psi *= s_pow
            scale_exp += int(e2)
            uf_l1 = uf_l1 * (mp.mpf(2) ** (-int(e2)))

    # Final right outer boundary weights for each requested outer_range
    results = []
    scale_iv = mp.iv.mpf(2) ** scale_exp
    for flux_outer in outer_ranges:
        tmp = psi.copy()
        mf = mult_fac
        uf = uf_l1
        for py in range(P):
            w = w0_s if (py in flux_outer) else w0_b
            sh = [1] * P
            sh[py] = q
            tmp *= w.reshape(sh)
            check_f64_nonneg_bounded(tmp, max_val=1e100, label="tm_right")
            mf = mf / (1 + u_iv) if bound_mode == "lo" else mf / (1 - u_iv)
            uf = uf * mp.mpf(w0_max) + mp.mpf(n_states) * iv_hi(eta_min_iv)
        s_fl = float(np.sum(tmp, dtype=np.float64))
        require(np.isfinite(s_fl) and s_fl > 0.0, "Non-finite or non-positive final sum")
        # Higham Theorem 3.1 sum bound over n_states nonnegative terms
        s_iv = mp.iv.mpf(s_fl)
        uf_tot = uf + mp.mpf(n_states) * iv_hi(eta_min_iv)
        if bound_mode == "lo":
            val_lo = iv_lo(((s_iv / (1 + g_sum)) * mf - mp.iv.mpf(uf_tot)) * scale_iv)
            require(val_lo > 0, "Certified lower bound not positive")
            results.append(val_lo)
        else:
            val_hi = iv_hi(((s_iv / (1 - g_sum)) * mf + mp.iv.mpf(uf_tot)) * scale_iv)
            results.append(val_hi)
    return results


def main():
    mp.mp.dps = 40
    mp.iv.dps = 35
    u_iv = mp.iv.mpf(2) ** (-53)
    eta_min_iv = mp.iv.mpf(2) ** (-1074)

    tc_upper_frac = Fraction(TC_UPPER_NUM, TC_UPPER_DEN)
    beta_frac = Fraction(TC_UPPER_DEN, TC_UPPER_NUM)
    beta_iv = iv_from_frac(beta_frac)

    # Verify our claimed T_c upper bound strictly beats Aizenman-Simon (1980): 1 / ln(1 + sqrt(2))
    as_tc_iv = 1 / mp.iv.log(1 + mp.iv.sqrt(2))
    require(iv_hi(iv_from_frac(tc_upper_frac)) < iv_lo(as_tc_iv),
            "Claimed T_c upper bound does not beat Aizenman-Simon (1980)")

    P = L_BOX - 1
    r = P // 2
    q = 2 * H_TRUNC + 1
    require(L_BOX % 2 == 1 and P == 2 * r and q == 2 * H_TRUNC + 1, "Invalid box geometry")

    # Stage 1: Rigorous first-principles Bessel enclosures I_k(beta) and I_tilde_m(beta)
    I_raw_iv, I_tilde_iv = build_certified_bessel_tables(beta_iv, H_TRUNC)

    # Build strictly lower-bounded float64 tables for Z_trunc(H)
    vals = np.arange(-H_TRUNC, H_TRUNC + 1, dtype=np.int32)
    I_raw_lo = np.array([f64_lo(iv_lo(z)) for z in I_raw_iv], dtype=np.float64)
    W_tr_lo = I_raw_lo[np.abs(vals[:, None] - vals[None, :])]
    w0_tr_lo = I_raw_lo[np.abs(vals)]

    # Build strictly upper-bounded float64 tables for periodic mod-q N_y^{(q)}
    I_tilde_hi = np.array([f64_hi(iv_hi(z)) for z in I_tilde_iv], dtype=np.float64)
    idx = np.arange(q, dtype=np.int32)
    W_per_hi = I_tilde_hi[(idx[:, None] - idx[None, :]) % q]
    W_per_shift_hi = I_tilde_hi[(idx[:, None] - idx[None, :] + 1) % q]
    w0_per_hi = I_tilde_hi[idx % q]
    w0_per_shift_hi = I_tilde_hi[(idx + 1) % q]

    # Stage 2: Certified lower bound Z_lo <= Z_B^{XY}(beta) via truncated dual-height TM
    Z_lo = run_certified_positive_tm(
        P, r, q, W_tr_lo, W_tr_lo, w0_tr_lo, w0_tr_lo, H_TRUNC,
        flux_right=False, outer_ranges=[()], bound_mode="lo",
        u_iv=u_iv, eta_min_iv=eta_min_iv,
    )[0]

    # Stage 3: Certified upper bounds N_y_hi >= N_y^{XY}(beta) for all D4-inequivalent boundary sites
    outer_ranges = [tuple(range(r, y_b)) for y_b in range(r, P + 1)]
    N_hi_list = run_certified_positive_tm(
        P, r, q, W_per_hi, W_per_shift_hi, w0_per_hi, w0_per_shift_hi, 0,
        flux_right=True, outer_ranges=outer_ranges, bound_mode="hi",
        u_iv=u_iv, eta_min_iv=eta_min_iv,
    )

    # Verify total boundary bond multiplicity = 4*L_BOX = 36
    mults = [4 if y_b == r else 8 for y_b in range(r, P + 1)]
    require(sum(mults) == 4 * L_BOX, "Boundary bond multiplicity mismatch")

    # Stage 4: Certify Lieb-Rivasseau criterion phi_beta(B) = (beta/2) * sum mult * (N_y / Z) < 1
    tot_c_hi_iv = mp.iv.mpf(0)
    z_lo_iv = mp.iv.mpf(Z_lo)
    for mult, n_hi in zip(mults, N_hi_list):
        tot_c_hi_iv = tot_c_hi_iv + mp.iv.mpf(mult) * (mp.iv.mpf(n_hi) / z_lo_iv)
    phi_hi_iv = (beta_iv / 2) * tot_c_hi_iv
    phi_hi = iv_hi(phi_hi_iv)

    print(f"# 2D XY box {L_BOX}x{L_BOX} (q={q}, H={H_TRUNC}) at beta = {beta_frac} = {float(beta_frac):.8f} "
          f"(T = {tc_upper_frac} = {float(tc_upper_frac):.6f})", file=sys.stderr)
    print(f"# Certified Lieb-Rivasseau phi_beta(B) <= {mp.nstr(phi_hi, 10)} < 1 "
          f"(margin = {mp.nstr(1 - phi_hi, 6)})", file=sys.stderr)
    print(f"# Beats Aizenman-Simon (1980) T_c <= {mp.nstr(iv_lo(as_tc_iv), 8)} by "
          f"-{mp.nstr(iv_lo(as_tc_iv) - iv_hi(iv_from_frac(tc_upper_frac)), 6)}", file=sys.stderr)

    require(phi_hi < mp.mpf(1), f"Lieb-Rivasseau criterion failed: phi_hi = {phi_hi} >= 1")

    print(json.dumps({"interval": ["0", f"{TC_UPPER_NUM}/{TC_UPPER_DEN}"]}))


if __name__ == "__main__":
    main()
