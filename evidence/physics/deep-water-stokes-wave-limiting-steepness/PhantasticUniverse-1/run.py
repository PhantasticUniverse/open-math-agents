#!/usr/bin/env python3
"""
Rigorous computer-assisted enclosure of the limiting steepness s_ext = H / lambda
of the extreme (120-degree corner) periodic deep-water Stokes wave.

Proof architecture (100% outward-rounded interval arithmetic via mpmath.iv):
1. Enclose the corner-singularity exponents alpha_1, alpha_2, alpha_3 solving
   tan(pi * alpha / 2) = sqrt(3) * (alpha + 1) via rigorous IVT bisection.
2. Define an explicit approximate inclination angle theta_tilde(s) on [0, pi]
   as (pi - s)/6 plus a finite linear combination of exact preimage eigenfunctions
   psi_beta(s) = -(2 sin(s/2))^beta sin(beta (pi - s)/2) and sin(k s), with exact
   rational coefficients satisfying theta_tilde'(0+) = 0 identically.
3. By the exact periodic Hilbert-transform identity K[phi_beta] = psi_beta,
   the Nekrasov residual satisfies N[theta_tilde](s) - theta_tilde(s) = K[g](s)
   for an explicit 1D function g(t) with zero integral operator. Rigorously bound
   ||N[theta_tilde] - theta_tilde||_inf <= Y via analytic 1-term cancellation on
   [0, t_0] and order-6 Taylor jets with Lagrange remainder on [t_0, pi], while
   simultaneously enclosing I_sin(theta_tilde) and I_cos(theta_tilde).
4. Rigorously prove ||D N[theta_tilde]||_{L^inf -> L^inf} <= L_0 < 1 over the
   entire continuum s in (0, pi] (analytic comparison to the half-line kernel on
   (0, s_*], exact-monotone interval matrix enclosure on [s_*, pi]) and add the
   explicit Fubini Lipschitz perturbation bound C_lip * r on B(theta_tilde, r).
5. Apply the Banach Contraction Mapping Theorem on B(theta_tilde, r) (r = Y/(1-L))
   together with positivity of theta* on (0, pi) and Kobayashi (2010) global
   uniqueness of the odd positive solution of Nekrasov's limiting equation.
6. Propagate ||theta* - theta_tilde||_inf <= r rigorously into the exact steepness
   formula s_ext = (3/4) * I_sin(theta*)^(2/3) / I_cos(theta*).
"""

import json
import sys
from fractions import Fraction
import mpmath as mp

# Exact rational coefficients (integer / 10^14) for the 16 singular modes psi_{beta_j}
# and 20 Fourier sine modes sin(k s). The k=1 sine coefficient a_1 is computed exactly
# from a_1 = 1/6 - sum_{k=2}^{20} k * a_k so that the linear slope at s=0 vanishes identically.
C_COEFFS_STR = [
    "0.22446913535360",
    "-0.01056028651117",
    "-0.00017475090522",
    "-0.00021241952288",
    "-0.06317445460361",
    "-0.00378453517058",
    "0.09009183576191",
    "-0.01866085967058",
    "-0.05015183180346",
    "0.04536880078151",
    "0.13743609588972",
    "0.00795213737052",
    "-0.17868166057642",
    "0.06903243240167",
    "0.01390558325694",
    "-0.00801380447038",
]

A_COEFFS_STR = [
    "0.14838050313262",  # replaced by exact 1/6 - sum_{k=2}^{20} k * a_k
    "0.06471452157390",
    "-0.03517574983862",
    "0.00865349669905",
    "-0.00800369701159",
    "-0.00003259199525",
    "-0.00000193289952",
    "-0.00000021158651",
    "-0.00000003165073",
    "-0.00000000566171",
    "-0.00000000111252",
    "-0.00000000022201",
    "-0.00000000003971",
    "-0.00000000000390",
    "0.00000000000159",
    "0.00000000000148",
    "0.00000000000080",
    "0.00000000000035",
    "0.00000000000013",
    "0.00000000000003",
]


def iv_lo(x):
    return mp.mpf(x.a)


def iv_hi(x):
    return mp.mpf(x.b)


def iv_from_frac(fr):
    return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def bisect_alpha(lo_str, hi_str, steps=90):
    """Rigorously enclose a root of tan(pi*a/2) - sqrt(3)*(a + 1) = 0 via IVT."""
    lo = mp.mpf(lo_str)
    hi = mp.mpf(hi_str)

    def F_iv(x):
        return mp.iv.tan(mp.iv.pi * x / 2) - mp.iv.sqrt(3) * (x + 1)

    flo = F_iv(mp.iv.mpf(lo))
    fhi = F_iv(mp.iv.mpf(hi))
    require(iv_hi(flo) < 0 and iv_lo(fhi) > 0, f"IVT bracket failed on [{lo_str}, {hi_str}]")
    for _ in range(steps):
        mid = (lo + hi) / 2
        fmid = F_iv(mp.iv.mpf(mid))
        if iv_hi(fmid) < 0:
            lo = mid
        elif iv_lo(fmid) > 0:
            hi = mid
        else:
            break
    require(iv_hi(F_iv(mp.iv.mpf(lo))) < 0 and iv_lo(F_iv(mp.iv.mpf(hi))) > 0,
            "Final IVT verification failed")
    return mp.iv.mpf([lo, hi])


# ==============================================================================
# Order-D Taylor jet arithmetic in mpmath.iv (D = 6 -> 7 coefficients 0..6)
# ==============================================================================
D = 6


def j_add(a, b):
    return [a[i] + b[i] for i in range(D + 1)]


def j_sub(a, b):
    return [a[i] - b[i] for i in range(D + 1)]


def j_scale(a, s):
    return [a[i] * s for i in range(D + 1)]


def j_mul(a, b):
    out = []
    for k in range(D + 1):
        s = mp.iv.mpf(0)
        for j in range(k + 1):
            s = s + a[j] * b[k - j]
        out.append(s)
    return out


def j_div(a, b):
    require(not (iv_lo(b[0]) <= 0 <= iv_hi(b[0])), "Division by interval containing 0 in jet")
    inv = mp.iv.mpf(1) / b[0]
    c = [a[0] * inv]
    for k in range(1, D + 1):
        s = a[k]
        for j in range(1, k + 1):
            s = s - c[k - j] * b[j]
        c.append(s * inv)
    return c


def j_sincos(a):
    s = [mp.iv.sin(a[0])]
    c = [mp.iv.cos(a[0])]
    for k in range(1, D + 1):
        sk = mp.iv.mpf(0)
        ck = mp.iv.mpf(0)
        for j in range(1, k + 1):
            sk = sk + j * a[j] * c[k - j]
            ck = ck - j * a[j] * s[k - j]
        s.append(sk / k)
        c.append(ck / k)
    return s, c


def j_pow(a, p):
    require(iv_lo(a[0]) > 0, "Non-positive base in j_pow")
    y = [a[0] ** p]
    inv = mp.iv.mpf(1) / a[0]
    for k in range(1, D + 1):
        s = mp.iv.mpf(0)
        for j in range(1, k + 1):
            s = s + (p * j - (k - j)) * a[j] * y[k - j]
        y.append((s / k) * inv)
    return y


def make_basis(alpha1_iv, alpha2_iv, alpha3_iv):
    betas_iv = [
        alpha1_iv, 2 * alpha1_iv, 3 * alpha1_iv, 4 * alpha1_iv, 5 * alpha1_iv, 6 * alpha1_iv,
        alpha1_iv + 1, 2 * alpha1_iv + 1, 3 * alpha1_iv + 1, 4 * alpha1_iv + 1,
        alpha1_iv + 2, 2 * alpha1_iv + 2,
        alpha2_iv, alpha2_iv + alpha1_iv, alpha2_iv + 1,
        alpha3_iv,
    ]
    c_fracs = [Fraction(s) for s in C_COEFFS_STR]
    a_fracs = [Fraction(s) for s in A_COEFFS_STR]
    # Exact a_1 = 1/6 - sum_{k=2}^{20} k * a_k so that -1/6 + sum_{k=1}^{20} k * a_k == 0 identically!
    a_fracs[0] = Fraction(1, 6) - sum((k + 1) * a_fracs[k] for k in range(1, len(a_fracs)))
    require(sum((k + 1) * a_fracs[k] for k in range(len(a_fracs))) == Fraction(1, 6),
            "Exact linear slope cancellation failed")
    c_iv = [iv_from_frac(fr) for fr in c_fracs]
    a_iv = [iv_from_frac(fr) for fr in a_fracs]
    return betas_iv, c_iv, a_iv


def eval_theta_and_L_jet(t_iv, betas_iv, c_iv, a_iv, use_cot=False):
    ZERO = mp.iv.mpf(0)
    ONE = mp.iv.mpf(1)
    PI = mp.iv.pi
    half_t = [t_iv / 2, mp.iv.mpf('0.5')] + [ZERO] * (D - 1)
    sh, ch = j_sincos(half_t)
    two_sh = j_scale(sh, mp.iv.mpf(2))

    th = [(PI - t_iv) / 6, -ONE / 6] + [ZERO] * (D - 1)
    Lt = [ZERO] * (D + 1)
    for j, b in enumerate(betas_iv):
        cj = c_iv[j]
        p_b = j_pow(two_sh, b)
        p_bm1 = j_div(p_b, two_sh)
        arg1 = [b * (PI - t_iv) / 2, -b / 2] + [ZERO] * (D - 1)
        s1, _ = j_sincos(arg1)
        th = j_add(th, j_scale(j_mul(p_b, s1), -cj))
        arg2 = [(b * PI - (b + 1) * t_iv) / 2, -(b + 1) / 2] + [ZERO] * (D - 1)
        _, c2 = j_sincos(arg2)
        Lt = j_add(Lt, j_scale(j_mul(p_bm1, c2), -3 * b * cj))

    for k, ak in enumerate(a_iv, start=1):
        arg = [k * t_iv, mp.iv.mpf(k)] + [ZERO] * (D - 1)
        sk, _ = j_sincos(arg)
        th = j_add(th, j_scale(sk, ak))
        Lt = j_add(Lt, j_scale(sk, 3 * k * ak))

    if use_cot:
        return th, Lt, j_scale(j_div(ch, sh), mp.iv.mpf('0.5'))
    return th, Lt, j_div(sh, ch)


def eval_theta_iv(t_iv, betas_iv, c_iv, a_iv):
    PI = mp.iv.pi
    res = (PI - t_iv) / 6
    two_sh = 2 * mp.iv.sin(t_iv / 2)
    for j, b in enumerate(betas_iv):
        res = res - c_iv[j] * (two_sh ** b) * mp.iv.sin(b * (PI - t_iv) / 2)
    for k, ak in enumerate(a_iv, start=1):
        res = res + ak * mp.iv.sin(k * t_iv)
    return res


def verify_residual_and_integrals(alpha1_iv, betas_iv, c_iv, a_iv):
    """
    Rigorously bound ||N[theta_tilde] - theta_tilde||_inf <= Y,
    and enclose I_sin(theta_tilde), I_cos(theta_tilde), and auxiliary
    sensitivity integrals J_cos_sf = int_0^pi (s/f) cos(theta) f^(-1/3) ds
    and J_fm13 = int_0^pi f^(-1/3) ds.
    """
    ZERO = mp.iv.mpf(0)
    ONE = mp.iv.mpf(1)
    PI = mp.iv.pi
    m_third = -ONE / 3

    # 1) Analytic 1-term cancellation on [0, t0] with t0 = 1e-6
    t0_mp = mp.mpf('1e-6')
    t0 = mp.iv.mpf(t0_mp)
    a1 = alpha1_iv
    c1 = c_iv[0]
    A1 = -c1 * mp.iv.sin(PI * a1 / 2)

    # Bound |theta_tilde(t) - (pi/6 + A1 * t^{a1})| <= C_th2 * t^{2*a1} on [0, t0]
    C_th2 = abs(c1) * (a1 / 2 + a1 * t0 / 24) * (t0 ** (1 - a1))
    for j in range(1, len(betas_iv)):
        C_th2 = C_th2 + abs(c_iv[j]) * (t0 ** (betas_iv[j] - 2 * a1))
    C_sin3 = sum(abs(a_iv[k - 1]) * (k ** 3) / 6 for k in range(1, len(a_iv) + 1))
    C_th2 = C_th2 + C_sin3 * (t0 ** (3 - 2 * a1))

    D_th1 = abs(A1) + C_th2 * (t0 ** a1)
    C_s2 = (mp.iv.sqrt(3) / 2) * C_th2 + (D_th1 ** 2) / 2

    # Rigorous enclosure of f(t0)
    f_main_t0 = t0 / 2 + (mp.iv.sqrt(3) / (2 * (a1 + 1))) * A1 * (t0 ** (a1 + 1))
    f_err_t0 = iv_hi((C_s2 / (2 * a1 + 1)) * (t0 ** (2 * a1 + 1)))
    f_cur = f_main_t0 + mp.iv.mpf([-f_err_t0, f_err_t0])

    # Rigorous enclosure of f(t)/t on (0, t0]
    f_dev_t0 = (mp.iv.sqrt(3) / (2 * (a1 + 1))) * abs(A1) * (t0 ** a1) + (C_s2 / (2 * a1 + 1)) * (t0 ** (2 * a1))
    f_ratio_0 = mp.iv.mpf('0.5') + mp.iv.mpf([-iv_hi(f_dev_t0), iv_hi(f_dev_t0)])
    require(iv_lo(f_ratio_0) > mp.mpf('0.49'), "f(t)/t lower bound on [0, t0] unexpectedly small")

    # Rigorous enclosure of theta_tilde(t) on [0, t0]
    th_err_0 = iv_hi(D_th1 * (t0 ** a1))
    th_0_iv = PI / 6 + mp.iv.mpf([-th_err_0, th_err_0])
    cos_0_iv = mp.iv.cos(th_0_iv)

    # Rigorous [0, t0] contributions to I_cos, J_cos_sf, J_fm13:
    # int_0^{t0} s^{-1/3} ds = (3/2) * t0^{2/3}
    int_s_m13 = mp.iv.mpf('1.5') * (t0 ** (mp.iv.mpf(2) / 3))
    I_cos = cos_0_iv * (f_ratio_0 ** m_third) * int_s_m13
    J_cos_sf = cos_0_iv * (f_ratio_0 ** (-mp.iv.mpf(4) / 3)) * int_s_m13
    J_fm13 = (f_ratio_0 ** m_third) * int_s_m13
    I_cos_th = cos_0_iv * t0

    # Analytic residual bound Y_0 on [0, t0]
    f_min_r = mp.iv.mpf(iv_lo(f_ratio_0))
    B1 = (mp.iv.sqrt(3) * a1 / (2 * (a1 + 1))) * A1
    C_rem1 = 2 * C_s2 * (1 + 1 / (2 * a1 + 1))
    F1 = (mp.iv.sqrt(3) / (2 * (a1 + 1))) * abs(A1) + (C_s2 / (2 * a1 + 1)) * (t0 ** a1)
    N1 = abs(B1) + C_s2 * (1 + 1 / (2 * a1 + 1)) * (t0 ** a1)
    C_rem2 = 2 * F1 * N1 / f_min_r
    r_pow_err = ((1 - (t0 ** 2) / 24) ** (a1 - 1)) - 1
    C_phi1_rem = 3 * a1 * abs(c1) * ((a1 + 1) / 2 * (t0 ** (1 - a1)) + r_pow_err / (t0 ** a1))
    C_other = (t0 ** (2 - 2 * a1)) / 6
    for j in range(1, len(betas_iv)):
        C_other = C_other + 3 * betas_iv[j] * abs(c_iv[j]) * (t0 ** (betas_iv[j] - 2 * a1))
    for k in range(1, len(a_iv) + 1):
        C_other = C_other + 3 * k * k * abs(a_iv[k - 1]) * (t0 ** (2 - 2 * a1))
    C_g2 = C_rem1 + C_rem2 + C_phi1_rem + C_other
    # Exact max_{s > 0} (1/(3*pi)) int_0^{t0} log|(s+t)/(s-t)| dt = 2*asinh(1)/(3*pi) * t0
    K_0_fac = 2 * mp.iv.log(1 + mp.iv.sqrt(2)) / (3 * PI)
    Y_0_iv = C_g2 * (t0 ** (2 * a1 - 1)) * K_0_fac * t0

    # 2) Graded mesh on [t0, pi]:
    #    - 500 geometric panels from 1e-6 to 0.3 (ratio ~ 1.0255)
    #    - 220 uniform panels from 0.3 to pi (h ~ 0.0129)
    n_geo = 500
    n_unif = 220
    t_mesh = []
    r_geo = (mp.mpf('0.3') / t0_mp) ** (mp.mpf(1) / n_geo)
    for i in range(n_geo):
        t_mesh.append(t0_mp * (r_geo ** i))
    for i in range(n_unif + 1):
        t_mesh.append(mp.mpf('0.3') + (mp.pi - mp.mpf('0.3')) * i / n_unif)

    Y_geo_iv = ZERO
    max_g_unif = mp.mpf(0)
    sin_max_val = iv_hi(mp.iv.sin(th_0_iv))
    th_max_val = iv_hi(th_0_iv)
    th_min_interior = mp.mpf(1)

    for i in range(len(t_mesh) - 1):
        a = t_mesh[i]
        b = t_mesh[i + 1]
        ta_iv = mp.iv.mpf(a)
        tb_iv = mp.iv.mpf(b)
        h_iv = tb_iv - ta_iv
        m_iv = (ta_iv + tb_iv) / 2
        I_iv = mp.iv.mpf([a, b])
        hh = h_iv / 2
        use_cot = (i >= n_geo)

        th_m, Lt_m, trig_m = eval_theta_and_L_jet(m_iv, betas_iv, c_iv, a_iv, use_cot=use_cot)
        s_m, c_m = j_sincos(th_m)
        th_I, Lt_I, trig_I = eval_theta_and_L_jet(I_iv, betas_iv, c_iv, a_iv, use_cot=use_cot)
        s_I, c_I = j_sincos(th_I)

        # Tight rigorous enclosure of theta_tilde on [a, b] via order-2 Taylor remainder
        th_rad = abs(th_m[1]) * hh + abs(th_I[2]) * (hh ** 2)
        th_panel_iv = th_m[0] + mp.iv.mpf([-iv_hi(th_rad), iv_hi(th_rad)])
        sin_panel_iv = mp.iv.sin(th_panel_iv)
        sin_max_val = max(sin_max_val, iv_hi(sin_panel_iv))
        th_max_val = max(th_max_val, iv_hi(th_panel_iv))
        if b < mp.pi - mp.mpf('0.02'):
            th_min_interior = min(th_min_interior, iv_lo(th_panel_iv))

        # Integrate sin(theta) using order-6 Taylor + Lagrange remainder s_I[6]
        df_left = ZERO
        df_right = ZERO
        hh_pow = hh
        for k in range(D):
            term = s_m[k] * hh_pow / (k + 1)
            df_right = df_right + term
            df_left = df_left + (term if k % 2 == 0 else -term)
            hh_pow = hh_pow * hh
        rem_f = s_I[D] * hh_pow / (D + 1)
        f_m = f_cur + df_left + rem_f
        f_next = f_m + df_right + rem_f

        f_jet_m = [f_m] + [s_m[k] / (k + 1) for k in range(D)]
        f_I_val = mp.iv.mpf([iv_lo(f_cur), iv_hi(f_next)])
        f_jet_I = [f_I_val] + [s_I[k] / (k + 1) for k in range(D)]

        # Enclose g(t) on [a, b]
        if use_cot:
            g_m = j_sub(j_sub(j_div(s_m, f_jet_m), trig_m), Lt_m)
            g_I = j_sub(j_sub(j_div(s_I, f_jet_I), trig_I), Lt_I)
        else:
            num_m = j_sub(j_mul(s_m, trig_m), j_scale(f_jet_m, mp.iv.mpf('0.5')))
            den_m = j_mul(f_jet_m, trig_m)
            g_m = j_sub(j_div(num_m, den_m), Lt_m)
            num_I = j_sub(j_mul(s_I, trig_I), j_scale(f_jet_I, mp.iv.mpf('0.5')))
            den_I = j_mul(f_jet_I, trig_I)
            g_I = j_sub(j_div(num_I, den_I), Lt_I)

        bound_iv = ZERO
        hh_p = ONE
        for k in range(D):
            bound_iv = bound_iv + abs(g_m[k]) * hh_p
            hh_p = hh_p * hh
        bound_iv = bound_iv + abs(g_I[D]) * hh_p

        if i < n_geo:
            K_int_panel = (h_iv / (3 * PI)) * (mp.iv.log(4 * tb_iv / h_iv) + 1)
            Y_geo_iv = Y_geo_iv + bound_iv * K_int_panel
        else:
            if iv_hi(bound_iv) > max_g_unif:
                max_g_unif = iv_hi(bound_iv)

        # Simultaneously integrate I_cos(theta_tilde) = int cos(theta) * f^{-1/3} ds
        # using order-6 Taylor jet on [a, b] (exact even terms + remainder)!
        fm13_m = j_pow(f_jet_m, m_third)
        fm13_I = j_pow(f_jet_I, m_third)
        ic_m = j_mul(c_m, fm13_m)
        ic_I = j_mul(c_I, fm13_I)
        # int_{-hh}^{hh} sum_{k=0}^6 ic_k d^k dd = 2 * (ic_0*hh + ic_2*hh^3/3 + ic_4*hh^5/5 + ic_I6*hh^7/7)
        hh2 = hh * hh
        dI_cos = 2 * hh * (ic_m[0] + ic_m[2] * hh2 / 3 + ic_m[4] * (hh2 ** 2) / 5 + ic_I[6] * (hh2 ** 3) / 7)
        I_cos = I_cos + dI_cos

        # Coarse (1st-order) rigorous enclosures for perturbation sensitivity integrals
        J_cos_sf = J_cos_sf + c_I[0] * (I_iv / f_I_val) * (f_I_val ** m_third) * h_iv
        J_fm13 = J_fm13 + (f_I_val ** m_third) * h_iv
        I_cos_th = I_cos_th + c_I[0] * h_iv

        f_cur = f_next

    # Catalan constant G < 0.916 -> sup_s (1/(3*pi)) int_0^pi K(s,t) dt = 4*G/(3*pi) < 4*0.916/(3*pi)
    catalan_hi = mp.iv.mpf('0.916')
    Y_unif_iv = (4 * catalan_hi / (3 * PI)) * mp.iv.mpf(max_g_unif)
    Y_total = iv_hi(Y_0_iv + Y_geo_iv + Y_unif_iv)

    require(th_max_val < mp.mpf('0.60') and th_min_interior > mp.mpf('0.001'),
            "theta_tilde profile bounds sanity check failed")
    return {
        "Y_0": iv_hi(Y_0_iv),
        "Y_geo": iv_hi(Y_geo_iv),
        "Y_unif": iv_hi(Y_unif_iv),
        "Y_total": Y_total,
        "I_sin": f_cur,
        "I_cos": I_cos,
        "J_cos_sf": J_cos_sf,
        "J_fm13": J_fm13,
        "I_cos_th": I_cos_th,
        "sin_max": sin_max_val,
    }


def K_point_iv(s_val, t_val):
    s_iv = mp.iv.mpf(s_val)
    t_iv = mp.iv.mpf(t_val)
    return mp.iv.log(mp.iv.sin((s_iv + t_iv) / 2) / abs(mp.iv.sin((s_iv - t_iv) / 2)))


def int_K_upper_iv(sa, sb, a, b):
    """Rigorous outward-rounded upper bound on sup_{s in [sa, sb]} int_a^b log|(s+t)/(s-t)| dt."""
    a_iv = mp.iv.mpf(a)
    b_iv = mp.iv.mpf(b)
    sa_iv = mp.iv.mpf(sa)
    sb_iv = mp.iv.mpf(sb)
    h_iv = b_iv - a_iv
    p1 = h_iv * mp.iv.log(sb_iv + b_iv)
    if sb >= a and sa <= b:
        p2 = h_iv * (1 - mp.iv.log(h_iv / 2))
    else:
        s_cl = sb_iv if sb < a else sa_iv
        d1 = abs(b_iv - s_cl)
        d2 = abs(a_iv - s_cl)
        dm = d1 if iv_hi(d1) >= iv_hi(d2) else d2
        dn = d2 if iv_hi(d1) >= iv_hi(d2) else d1
        p2 = h_iv - dm * mp.iv.log(dm) + (dn * mp.iv.log(dn) if iv_lo(dn) > 0 else mp.iv.mpf(0))
    return iv_hi(p1 + p2)


def int_K_lower_iv(sa, sb, a, b):
    """Rigorous outward-rounded lower bound on inf_{s in [sa, sb]} int_a^b K(s, t) dt."""
    a_iv = mp.iv.mpf(a)
    b_iv = mp.iv.mpf(b)
    sa_iv = mp.iv.mpf(sa)
    sb_iv = mp.iv.mpf(sb)
    h_iv = b_iv - a_iv
    s1 = mp.iv.sin((sa_iv + a_iv) / 2)
    s2 = mp.iv.sin((sb_iv + b_iv) / 2)
    smin = min(iv_lo(s1), iv_lo(s2))
    if smin <= 0:
        return mp.mpf(0)
    p1 = h_iv * mp.iv.log(2 * mp.iv.mpf(smin))
    mid = (a + b) / 2
    s_far = sa_iv if abs(sa - mid) >= abs(sb - mid) else sb_iv

    def antideriv_log(x_iv):
        if iv_hi(x_iv) <= 0:
            return mp.iv.mpf(0)
        return x_iv * (mp.iv.log(x_iv) - 1)

    if iv_hi(s_far) <= a:
        p2 = antideriv_log(b_iv - s_far) - antideriv_log(a_iv - s_far)
    elif iv_lo(s_far) >= b:
        p2 = antideriv_log(s_far - a_iv) - antideriv_log(s_far - b_iv)
    else:
        p2 = antideriv_log(b_iv - s_far) + antideriv_log(s_far - a_iv)
    val = iv_lo(p1 - p2)
    return val if val > 0 else mp.mpf(0)


def verify_contraction(betas_iv, c_iv, a_iv):
    """
    Rigorously prove ||D N[theta_tilde]||_{L^inf -> L^inf} <= L_0 < 1
    and return L_0 along with the lower bound c_f <= inf_{u in (0, pi]} f_tilde(u)/u.
    """
    PI = mp.iv.pi

    # Mesh covering [0, pi]:
    # [0, 0.00005] + 45 geometric panels to s_star=0.005 + 180 geometric to 0.3 + 260 uniform to pi
    u1_val = mp.mpf('0.00005')
    s_star = mp.mpf('0.005')
    u_nodes = [mp.mpf(0), u1_val]
    n_pre = 45
    r_pre = (s_star / u1_val) ** (mp.mpf(1) / n_pre)
    for i in range(1, n_pre + 1):
        u_nodes.append(u1_val * (r_pre ** i))
    idx_s_star = len(u_nodes) - 1
    n_geo = 180
    r_g = (mp.mpf('0.3') / s_star) ** (mp.mpf(1) / n_geo)
    for i in range(1, n_geo + 1):
        u_nodes.append(s_star * (r_g ** i))
    n_unif = 260
    for i in range(1, n_unif + 1):
        u_nodes.append(mp.mpf('0.3') + (mp.pi - mp.mpf('0.3')) * i / n_unif)
    M = len(u_nodes) - 1

    th_J = []
    sin_J = []
    cos_J = []
    f_nodes = [mp.iv.mpf(0)]
    f_J = []
    for j in range(M):
        a = u_nodes[j]
        b = u_nodes[j + 1]
        h_iv = mp.iv.mpf(b) - mp.iv.mpf(a)
        if j == 0:
            b_iv = mp.iv.mpf(b)
            err0 = b_iv / 6
            for idx_b, bb in enumerate(betas_iv):
                err0 = err0 + abs(c_iv[idx_b]) * (b_iv ** bb)
            for k, ak in enumerate(a_iv, start=1):
                err0 = err0 + abs(ak) * k * b_iv
            th = PI / 6 + mp.iv.mpf([-iv_hi(err0), iv_hi(err0)])
        else:
            th = eval_theta_iv(mp.iv.mpf([a, b]), betas_iv, c_iv, a_iv)
        s_iv = mp.iv.sin(th)
        c_val = mp.iv.cos(th)
        th_J.append(th)
        sin_J.append(s_iv)
        cos_J.append(c_val)
        f_next = f_nodes[-1] + s_iv * h_iv
        f_J.append(mp.iv.mpf([iv_lo(f_nodes[-1]), iv_hi(f_next)]))
        f_nodes.append(f_next)

    # Rigorous lower bound c_f = inf_{u in (0, pi]} f(u)/u
    c_f_min = iv_lo(sin_J[0])
    for j in range(1, M):
        r1 = iv_lo(f_nodes[j] / mp.iv.mpf(u_nodes[j]))
        r2 = iv_lo((f_nodes[j] + sin_J[j] * (mp.iv.mpf(u_nodes[j + 1]) - mp.iv.mpf(u_nodes[j])))
                   / mp.iv.mpf(u_nodes[j + 1]))
        c_f_min = min(c_f_min, r1, r2)
    require(c_f_min > mp.mpf('0.20'), f"c_f_min too small: {c_f_min}")

    # Regime 3A: Analytic bound for ALL s in (0, s_star]
    j_U = next(j for j in range(M) if u_nodes[j] >= mp.mpf('0.05'))
    U_cut = mp.iv.mpf(u_nodes[j_U])
    s_star_iv = mp.iv.mpf(s_star)

    L_base = 4 * mp.iv.log(1 + mp.iv.sqrt(2)) / (mp.iv.sqrt(3) * PI)
    cos_U_max = mp.iv.mpf(max(iv_hi(cos_J[j]) for j in range(j_U)))
    L_base_scaled = L_base * (cos_U_max / (mp.iv.sqrt(3) / 2))

    s_U_lo = min(iv_lo(sin_J[j]) for j in range(j_U))
    s_U_hi = max(iv_hi(sin_J[j]) for j in range(j_U))
    ratio_f = mp.iv.mpf([s_U_lo, s_U_hi])
    sin_U_iv = mp.iv.mpf([s_U_lo, s_U_hi])
    dev1 = abs(1 / ratio_f - 2)
    dev2 = abs(sin_U_iv / (ratio_f ** 2) - 2)
    L_prof = cos_U_max * (dev1 + dev2) * (PI / 6)

    L_kdiff = (mp.iv.mpf('0.68') / (3 * PI)) * s_star_iv * U_cut
    L_trunc = (4 * cos_U_max / (3 * PI)) * s_star_iv / (2 * (U_cut - s_star_iv))

    L_tail = mp.iv.mpf(0)
    for j in range(j_U, M):
        ua_iv = mp.iv.mpf(u_nodes[j])
        ub_iv = mp.iv.mpf(u_nodes[j + 1])
        h_iv = ub_iv - ua_iv
        K_hi = 2 * s_star_iv / (ua_iv - s_star_iv)
        t1 = mp.iv.mpf(iv_hi(cos_J[j])) * K_hi / mp.iv.mpf(iv_lo(f_nodes[j])) * h_iv
        t2 = ub_iv * K_hi * mp.iv.mpf(iv_hi(sin_J[j])) / (mp.iv.mpf(iv_lo(f_nodes[j])) ** 2) * h_iv
        L_tail = L_tail + (t1 + t2) / (3 * PI)

    L_3A = iv_hi(L_base_scaled + L_prof + L_kdiff + L_trunc + L_tail)

    # Regime 3B: Exact-monotone interval matrix bound for ALL s in [s_star, pi]
    w_J = [None] + [sin_J[j] / (f_J[j] ** 2) for j in range(1, M)]
    max_L_3B = mp.mpf(0)
    u1 = u_nodes[1]
    u1_iv = mp.iv.mpf(u1)

    for i in range(idx_s_star, M):
        sa = u_nodes[i]
        sb = u_nodes[i + 1]
        I_s = mp.iv.mpf([sa, sb])

        Q_lo = [mp.mpf(0)] * M
        Q_hi = [mp.mpf(0)] * M
        K_iv_row = [None] * M
        for j in range(1, M):
            ua = u_nodes[j]
            ub = u_nodes[j + 1]
            h_iv = mp.iv.mpf(ub) - mp.iv.mpf(ua)
            if abs(j - i) >= 2:
                if ub < sa:
                    k_lo = iv_lo(K_point_iv(sb, ua))
                    k_hi = iv_hi(K_point_iv(sa, ub))
                else:
                    k_lo = iv_lo(K_point_iv(sa, ub))
                    k_hi = iv_hi(K_point_iv(sb, ua))
                K_ij = mp.iv.mpf([k_lo, k_hi])
                K_iv_row[j] = K_ij
                q_iv = K_ij * w_J[j] * h_iv
                Q_lo[j] = iv_lo(q_iv)
                Q_hi[j] = iv_hi(q_iv)
            else:
                Q_lo[j] = iv_lo(mp.iv.mpf(int_K_lower_iv(sa, sb, ua, ub)) * mp.iv.mpf(iv_lo(w_J[j])))
                Q_hi[j] = iv_hi(mp.iv.mpf(int_K_upper_iv(sa, sb, ua, ub)) * mp.iv.mpf(iv_hi(w_J[j])))

        # Outward-rounded suffix sums
        S_lo = [mp.mpf(0)] * (M + 1)
        S_hi = [mp.mpf(0)] * (M + 1)
        acc_lo = mp.iv.mpf(0)
        acc_hi = mp.iv.mpf(0)
        for j in range(M - 1, 0, -1):
            acc_lo = acc_lo + mp.iv.mpf(Q_lo[j])
            acc_hi = acc_hi + mp.iv.mpf(Q_hi[j])
            S_lo[j] = iv_lo(acc_lo)
            S_hi[j] = iv_hi(acc_hi)

        row_sum = mp.iv.mpf(0)
        # j = 0: exact IBP on [0, u_1]
        K_s_u1_iv = mp.iv.mpf([iv_lo(K_point_iv(sb, u1)), iv_hi(K_point_iv(sa, u1))])
        M_u1_iv = K_s_u1_iv / f_nodes[1] - mp.iv.mpf([S_lo[1], S_hi[1]])
        dtK_max = mp.iv.sin(I_s) / (mp.iv.cos(u1_iv) - mp.iv.cos(mp.iv.mpf(sa)))
        term_j0 = u1_iv * (mp.iv.mpf(iv_hi(abs(M_u1_iv))) + mp.iv.mpf(iv_hi(dtK_max)) / mp.iv.mpf(iv_lo(sin_J[0])))
        row_sum = row_sum + mp.iv.mpf(iv_hi(cos_J[0])) * term_j0

        for j in range(1, M):
            ua = u_nodes[j]
            ub = u_nodes[j + 1]
            h_iv = mp.iv.mpf(ub) - mp.iv.mpf(ua)
            cos_hi = mp.iv.mpf(iv_hi(cos_J[j]))
            if abs(j - i) >= 2:
                M_iv = K_iv_row[j] / f_J[j] - mp.iv.mpf([S_lo[j + 1], S_hi[j]])
                row_sum = row_sum + cos_hi * mp.iv.mpf(iv_hi(abs(M_iv))) * h_iv
            else:
                s1 = mp.iv.sin((mp.iv.mpf(sa) + mp.iv.mpf(ua)) / 2)
                s2 = mp.iv.sin((mp.iv.mpf(sb) + mp.iv.mpf(ub)) / 2)
                smin_k = min(iv_lo(s1), iv_lo(s2))
                dmax_k = max(abs(sb - ua), abs(sa - ub))
                if smin_k > 0 and dmax_k > 0:
                    K_min_val = iv_lo(mp.iv.log(2 * mp.iv.mpf(smin_k) / mp.iv.mpf(dmax_k)))
                    if K_min_val < 0:
                        K_min_val = mp.mpf(0)
                else:
                    K_min_val = mp.mpf(0)
                a_min = iv_lo(mp.iv.mpf(K_min_val) / mp.iv.mpf(iv_hi(f_J[j])))
                int_K = mp.iv.mpf(int_K_upper_iv(sa, sb, ua, ub))
                if a_min >= S_hi[j]:
                    panel_int = int_K / mp.iv.mpf(iv_lo(f_J[j])) - mp.iv.mpf(S_lo[j + 1]) * h_iv
                else:
                    m_sub = min(a_min, S_lo[j + 1])
                    panel_int = int_K / mp.iv.mpf(iv_lo(f_J[j])) + (mp.iv.mpf(S_hi[j]) - 2 * mp.iv.mpf(m_sub)) * h_iv
                row_sum = row_sum + cos_hi * panel_int

        L_i = iv_hi(row_sum / (3 * PI))
        if L_i > max_L_3B:
            max_L_3B = L_i

    L_0 = max(L_3A, max_L_3B)
    require(L_0 < mp.mpf(1), f"Contraction failed: L_0 = {L_0} >= 1")
    return L_0, L_3A, max_L_3B, c_f_min


def outward_decimal_interval(x_iv, digits=11):
    """Return exact decimal string endpoints [lo_str, hi_str] outward-enclosing x_iv."""
    scale = 10 ** digits
    lo_scaled = int(mp.floor(iv_lo(x_iv) * scale))
    hi_scaled = int(mp.ceil(iv_hi(x_iv) * scale))
    lo_fr = Fraction(lo_scaled, scale)
    hi_fr = Fraction(hi_scaled, scale)
    require(mp.mpf(lo_fr.numerator) / mp.mpf(lo_fr.denominator) <= iv_lo(x_iv), "Lower rounding check failed")
    require(mp.mpf(hi_fr.numerator) / mp.mpf(hi_fr.denominator) >= iv_hi(x_iv), "Upper rounding check failed")
    lo_str = f"{lo_scaled // scale}.{lo_scaled % scale:0{digits}d}"
    hi_str = f"{hi_scaled // scale}.{hi_scaled % scale:0{digits}d}"
    require(Fraction(lo_str) == lo_fr and Fraction(hi_str) == hi_fr, "Decimal formatting check failed")
    return lo_str, hi_str


def main():
    # High precision for Stage 1 (root bisection, residual, integrals)
    mp.mp.dps = 30
    mp.iv.dps = 25

    alpha1_iv = bisect_alpha('0.80', '0.81')
    alpha2_iv = bisect_alpha('2.90', '2.91')
    alpha3_iv = bisect_alpha('4.93', '4.94')
    betas_iv, c_iv, a_iv = make_basis(alpha1_iv, alpha2_iv, alpha3_iv)

    res = verify_residual_and_integrals(alpha1_iv, betas_iv, c_iv, a_iv)
    Y = res["Y_total"]
    print(f"# Residual Y <= {mp.nstr(Y, 6)} (Y_0={mp.nstr(res['Y_0'], 4)}, Y_geo={mp.nstr(res['Y_geo'], 4)}, Y_unif={mp.nstr(res['Y_unif'], 4)})", file=sys.stderr)

    # Stage 2: Global contraction bound (dps=18 is plenty for L_0 < 0.96)
    mp.iv.dps = 18
    L_0, L_3A, L_3B, c_f = verify_contraction(betas_iv, c_iv, a_iv)
    print(f"# Contraction L_0 <= {mp.nstr(L_0, 6)} (L_3A={mp.nstr(L_3A, 6)}, L_3B={mp.nstr(L_3B, 6)}, c_f={mp.nstr(c_f, 5)})", file=sys.stderr)

    # Restore dps=25 for Banach radius & steepness propagation
    mp.iv.dps = 25
    PI = mp.iv.pi

    # Choose candidate radius r = 2 * Y / (1 - L_0) and verify Y + (L_0 + C_lip * r) * r <= r!
    L_0_iv = mp.iv.mpf(L_0)
    Y_iv = mp.iv.mpf(Y)
    c_f_iv = mp.iv.mpf(c_f)
    r_cand = mp.iv.mpf(iv_hi(mp.iv.mpf('1.05') * Y_iv / (1 - L_0_iv)))
    require(iv_hi(r_cand) < mp.mpf('1e-6'), f"Candidate radius too large: {r_cand}")

    # Explicit Fubini Lipschitz bound on ||D N[theta] - D N[theta_tilde]||_inf for theta in B(theta_tilde, r):
    # ||D N[theta] - D N[theta_tilde]|| <= r * [2 + (pi/6) * (1/(c_f*(c_f - r)) + 1/(c_f - r)^2 + 2/(c_f*(c_f - r)^2))]
    c_fm = c_f_iv - r_cand
    require(iv_lo(c_fm) > 0, "c_f - r must be positive")
    C_lip = 2 + (PI / 6) * (1 / (c_f_iv * c_fm) + 1 / (c_fm ** 2) + 2 / (c_f_iv * (c_fm ** 2)))
    L_ball = L_0_iv + C_lip * r_cand
    require(iv_hi(L_ball) < 1, f"Ball contraction failed: L_ball = {L_ball}")
    require(iv_hi(Y_iv + L_ball * r_cand) <= iv_lo(r_cand),
            f"Banach self-map condition Y + L*r <= r failed: {Y_iv + L_ball * r_cand} vs {r_cand}")
    r_val = mp.iv.mpf(iv_hi(r_cand))
    print(f"# Banach theorem verified: L_ball <= {mp.nstr(iv_hi(L_ball), 6)} < 1, r = {mp.nstr(iv_hi(r_val), 5)}", file=sys.stderr)

    # Stage 3: Propagate ||theta* - theta_tilde||_inf <= r into s_ext = (3/4) * I_sin^(2/3) / I_cos!
    # 1) |I_sin(theta*) - I_sin(theta_tilde)| <= r * int_0^pi cos(theta_tilde) du + (pi/2) * r^2
    #    (since |sin(a+d) - sin(a)| <= cos(a)*|d| + d^2/2 for a in [0, pi/2])
    dI_sin = iv_hi(r_val * res["I_cos_th"] + (PI / 2) * (r_val ** 2))
    I_sin_star = res["I_sin"] + mp.iv.mpf([-dI_sin, dI_sin])

    # 2) |I_cos(theta*) - I_cos(theta_tilde)|:
    #    Write cos(theta*) f*^(-1/3) - cos(theta_tilde) f_tilde^(-1/3)
    #    = cos(theta_tilde) * (f*^(-1/3) - f_tilde^(-1/3)) + (cos(theta*) - cos(theta_tilde)) * f*^(-1/3).
    #    For the first term: |f*(s) - f_tilde(s)| <= r * s, so f*(s)/f_tilde(s) in [1 - r*s/f_tilde, 1 + r*s/f_tilde].
    #    By convexity of x^(-1/3), |(1 + u)^(-1/3) - 1| <= (1/3) * (1 - u_max)^(-4/3) * |u| for |u| <= u_max = r / c_f!
    #    For the second term: |cos(theta*) - cos(theta_tilde)| <= (sin_max + r) * r,
    #    and f*(s)^(-1/3) <= (1 - r / c_f)^(-1/3) * f_tilde(s)^(-1/3).
    u_max = r_val / c_f_iv
    require(iv_hi(u_max) < mp.mpf('1e-5'), "u_max too large")
    fac_f = (mp.iv.mpf(1) / 3) * ((1 - u_max) ** (-mp.iv.mpf(4) / 3))
    term_cos_1 = fac_f * r_val * res["J_cos_sf"]
    term_cos_2 = (mp.iv.mpf(res["sin_max"]) + r_val) * r_val * ((1 - u_max) ** (-mp.iv.mpf(1) / 3)) * res["J_fm13"]
    dI_cos = iv_hi(term_cos_1 + term_cos_2)
    I_cos_star = res["I_cos"] + mp.iv.mpf([-dI_cos, dI_cos])

    s_ext_iv = mp.iv.mpf('0.75') * (I_sin_star ** (mp.iv.mpf(2) / 3)) / I_cos_star
    width = iv_hi(s_ext_iv) - iv_lo(s_ext_iv)
    require(width > 0 and width < mp.mpf('1e-8'), f"Target width 1e-8 not met: width = {width}")

    lo_str, hi_str = outward_decimal_interval(s_ext_iv, digits=11)
    final_width = Fraction(hi_str) - Fraction(lo_str)
    require(final_width <= Fraction(1, 10**8), f"Rounded width exceeds 1e-8: {float(final_width):.3e}")
    print(f"# Certified s_ext = [{lo_str}, {hi_str}] (width = {float(final_width):.3e} < 1e-8!)", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
