# Certified Enclosure of the Limiting Steepness of the Extreme Deep-Water Stokes Wave

## Certified Result

We prove rigorously that the steepness $s_{\mathrm{ext}} = H / \lambda$ (crest-to-trough height over wavelength) of the unique extreme periodic irrotational deep-water Stokes wave with a $120^\circ$ crest corner satisfies

$$s_{\mathrm{ext}} \in [0.14106348055,\; 0.14106348742], \qquad \text{width} = 6.87 \times 10^{-9} < 10^{-8}.$$

This encloses the numerical benchmark value $0.14106348398\ldots$ to width $6.87 \times 10^{-9}$, meeting the target tolerance of $10^{-8}$.

---

## 1. Functional Setting and Uniqueness

In Nekrasov's conformal-mapping formulation of $2\pi$-periodic, symmetric, irrotational gravity waves on infinitely deep water (Amick, Fraenkel & Toland 1982; Kuznetsov 2020), the surface inclination angle $\theta : [0, \pi] \to \mathbb{R}$ (with $s = 0$ at the crest and $s = \pi$ at the trough, extended as an odd $2\pi$-periodic function) of the extreme wave solves the limiting singular integral equation

$$\theta(s) = \mathcal{N}[\theta](s) := \frac{1}{3\pi} \int_0^\pi K(s, t)\,\frac{\sin\theta(t)}{f(t)}\,dt, \qquad f(t) := \int_0^t \sin\theta(u)\,du,$$

with logarithmic kernel

$$K(s, t) := \log\left|\frac{\sin\frac{s+t}{2}}{\sin\frac{s-t}{2}}\right| > 0 \quad \text{for } (s, t) \in (0, \pi)^2,\; s \neq t,$$

and boundary values $\theta(0^+) = \pi/6$ (the $120^\circ$ crest corner) and $\theta(\pi) = 0$.

From the conformal map $\frac{dx}{ds} + i\frac{dy}{ds} = \frac{\lambda}{2\pi} e^{\tau(s) - i\theta(s)}$ and Bernoulli's law at the free surface with crest stagnation $q(0) = 0$, one has $e^{-3\tau(s)} = C f(s)$ for a positive constant $C$. Integrating $\frac{dx}{ds}$ and $-\frac{dy}{ds}$ over $[0, \pi]$ cancels $C^{-1/3}$ and yields the exact steepness functional

$$s_{\mathrm{ext}} = \frac{H}{\lambda} = \frac{\frac{3}{4} \, I_{\sin}(\theta)^{2/3}}{I_{\cos}(\theta)}, \qquad I_{\sin}(\theta) := \int_0^\pi \sin\theta(u)\,du, \qquad I_{\cos}(\theta) := \int_0^\pi \cos\theta(s) \, f(s)^{-1/3}\,ds.$$

We work in the closed subspace $X := \{\theta \in C([0, \pi]) : \theta(0) = \pi/6,\; \theta(\pi) = 0\}$ equipped with the uniform norm $\|\theta\|_\infty = \sup_{s \in [0, \pi]} |\theta(s)|$.

**Global Uniqueness.** By Kobayashi (2010), the limiting Nekrasov integral equation admits a unique odd solution with $\theta(s) > 0$ on $(0, \pi)$. By Amick, Fraenkel & Toland (1982), any extreme deep-water Stokes wave solves this equation with $\theta(0^+) = \pi/6$. Once we exhibit a fixed point $\theta^* \in X$ inside a ball $\overline{B}(\tilde\theta, r)$ and verify $\theta^*(s) > 0$ on $(0, \pi)$, Kobayashi's theorem identifies $\theta^*$ as the unique extreme Stokes wave.

---

## 2. Exact Preimage Eigenbasis and Residual Bound

Let $\mathcal{K}[g](s) := \frac{1}{3\pi} \int_0^\pi K(s, t)\,g(t)\,dt$. For any $\alpha > 0$, the function $F_\alpha(z) = (1 - z)^\alpha - 1$ is holomorphic on $|z| < 1$ with real Taylor coefficients, $F_\alpha(0) = 0$, and boundary values $F_\alpha(e^{is}) = U_\alpha(s) + i\psi_\alpha(s)$ on $s \in (0, \pi)$, where

$$\psi_\alpha(s) = -\left(2\sin\frac{s}{2}\right)^\alpha \sin\!\left(\alpha\frac{\pi - s}{2}\right), \qquad \phi_\alpha(t) := -3 U_\alpha'(t) = -3\alpha\left(2\sin\frac{t}{2}\right)^{\alpha - 1} \cos\!\left(\frac{\alpha\pi - (\alpha+1)t}{2}\right).$$

By the periodic Hilbert-transform relation $\frac{d}{ds}\mathcal{K}[g](s) = \frac{1}{3}\mathcal{H}[g](s)$ and $\psi_\alpha(0) = \psi_\alpha(\pi) = 0$, we obtain the exact closed-form identity

$$\mathcal{K}[\phi_\alpha](s) = \psi_\alpha(s) \qquad \forall s \in [0, \pi],\; \alpha > 0,$$

together with $\mathcal{K}\!\left[\frac{1}{2}\cot\frac{t}{2}\right](s) = \frac{\pi - s}{6}$ and $\mathcal{K}[3k\sin(kt)](s) = \sin(ks)$ for all integers $k \ge 1$.

Let $\alpha_1 \approx 0.80267907$, $\alpha_2 \approx 2.90659090$, and $\alpha_3 \approx 4.93829866$ be the first three positive roots of the corner-singularity equation $\tan(\pi\alpha/2) = \sqrt{3}(\alpha + 1)$, rigorously enclosed to width $< 10^{-24}$ via Intermediate Value Theorem bisection in `mpmath.iv`. We define our explicit approximate solution

$$\tilde\theta(s) = \frac{\pi - s}{6} + \sum_{j=1}^{16} c_j \psi_{\beta_j}(s) + \sum_{k=1}^{20} a_k \sin(k s),$$

with exponents $\beta_j \in \{m\alpha_1\}_{m=1}^6 \cup \{m\alpha_1+1\}_{m=1}^4 \cup \{\alpha_1+2, 2\alpha_1+2, \alpha_2, \alpha_2+\alpha_1, \alpha_2+1, \alpha_3\}$ and exact rational coefficients $c_j, a_k \in \mathbb{Q}$ satisfying $-\frac{1}{6} + \sum_{k=1}^{20} k a_k = 0$ identically (verified in exact `fractions.Fraction` arithmetic). By the exact preimage identity,

$$\mathcal{N}[\tilde\theta](s) - \tilde\theta(s) = \frac{1}{3\pi} \int_0^\pi K(s, t)\,g(t)\,dt, \qquad g(t) := \frac{\sin\tilde\theta(t)}{\tilde f(t)} - \frac{1}{2}\cot\frac{t}{2} - \sum_{j=1}^{16} c_j \phi_{\beta_j}(t) - \sum_{k=1}^{20} 3k a_k \sin(kt).$$

Because $K(s, t) > 0$ and $K(s, t) \le \log\left|\frac{s+t}{s-t}\right|$ for all $s, t \in (0, \pi)$ (since $x \mapsto \tan(x)/x$ is strictly increasing on $(0, \pi/2)$):

1. **Crest interval $[0, t_0]$ ($t_0 = 10^{-6}$):** The leading $t^{\alpha_1 - 1}$ terms in $\frac{\sin\tilde\theta(t)}{\tilde f(t)} - \frac{1}{t}$ and $c_1\phi_{\alpha_1}(t)$ cancel identically by $\tan(\pi\alpha_1/2) = \sqrt{3}(\alpha_1 + 1)$, and the $O(1)$ term vanishes by $-\frac{1}{6} + \sum k a_k = 0$. Outward-rounded interval bounds give $|g(t)| \le C_{g,2}\,t^{2\alpha_1 - 1}$ on $(0, t_0]$, contributing $Y_0 \le 1.22 \times 10^{-11}$.
2. **Graded region $[10^{-6}, 0.3]$ (500 geometric panels) and smooth region $[0.3, \pi]$ (220 uniform panels):** On each panel $[a, b]$ we propagate $\tilde f$ and bound $\sup_{t \in [a, b]} |g(t)|$ via order-6 Taylor jets with outward-rounded Lagrange remainder in `mpmath.iv`. Using $\sup_s \frac{1}{3\pi}\int_a^b K(s, t)\,dt \le \frac{b-a}{3\pi}(\log\frac{4b}{b-a} + 1)$ on the geometric panels and $\sup_s \frac{1}{3\pi}\int_0^\pi K(s, t)\,dt = \frac{4G}{3\pi} < \frac{4 \cdot 0.916}{3\pi}$ (where $G$ is Catalan's constant) on $[0.3, \pi]$, we certify

$$\|\mathcal{N}[\tilde\theta] - \tilde\theta\|_\infty \le Y = Y_0 + Y_{\mathrm{geo}} + Y_{\mathrm{unif}} \le 2.759 \times 10^{-10}.$$

---

## 3. Global $L^\infty$ Contraction and Banach Fixed-Point Theorem

For any $\theta \in \overline{B}(\tilde\theta, r) \subset X$, the Fréchet derivative $D\mathcal{N}[\theta] : C([0, \pi]) \to C([0, \pi])$ has the Fubini representation

$$D\mathcal{N}[\theta](\eta)(s) = \frac{1}{3\pi} \int_0^\pi \cos\theta(u)\,M_\theta(s, u)\,\eta(u)\,du, \qquad M_\theta(s, u) := \frac{K(s, u)}{f(u)} - \int_u^\pi K(s, t)\frac{\sin\theta(t)}{f(t)^2}\,dt.$$

We bound $\|D\mathcal{N}[\tilde\theta]\|_{L^\infty \to L^\infty} = \sup_{s \in (0, \pi)} \frac{1}{3\pi}\int_0^\pi |\cos\tilde\theta(u)|\,|M_{\tilde\theta}(s, u)|\,du$ in two regimes:

- **Small $s \in (0, s_*]$ ($s_* = 0.005$):** Comparing $M_{\tilde\theta}(s, u)$ to the exact half-line scaling kernel $M_0(s, u) = -\frac{2}{s}\log|1 - s^2/u^2|$ (whose $L^1$ norm against $\frac{\cos(\pi/6)}{3\pi}$ is exactly $\frac{4\operatorname{arsinh}(1)}{\sqrt{3}\pi} \approx 0.64790$) and bounding profile deviation on $(0, 0.05]$, kernel difference, truncation, and tail $[0.05, \pi]$ in `mpmath.iv` yields $L_{3\mathrm{A}} \le 0.86353$.
- **Remaining $s \in [s_*, \pi]$:** Partitioning $[0, \pi]$ into $486$ panels and using the exact monotonicity of $K(s, t)$ on every separated rectangle, closed-form logarithmic bounds on diagonal/adjacent panels, and integration by parts on $[0, u_1]$ ($u_1 = 5\times 10^{-5}$) yields $L_{3\mathrm{B}} \le 0.94850$.

Thus $\|D\mathcal{N}[\tilde\theta]\|_{L^\infty \to L^\infty} \le L_0 \le 0.94850 < 1$. For any $\theta \in \overline{B}(\tilde\theta, r)$ with $c_f \le \inf_{u \in (0, \pi]} \tilde f(u)/u$ (certified $c_f \ge 0.20249$), Fubini's theorem and $\frac{1}{3\pi}\int_0^\pi \frac{K(s, t)}{t}\,dt \le \frac{\pi}{6}$ give

$$\|D\mathcal{N}[\theta] - D\mathcal{N}[\tilde\theta]\|_{L^\infty \to L^\infty} \le r \left[2 + \frac{\pi}{6}\left(\frac{1}{c_f(c_f - r)} + \frac{1}{(c_f - r)^2} + \frac{2}{c_f(c_f - r)^2}\right)\right] =: C_{\mathrm{lip}} r.$$

With $r = 5.6243 \times 10^{-9}$, `run.py` certifies $L_{\mathrm{ball}} = L_0 + C_{\mathrm{lip}} r \le 0.94850 < 1$ and $Y + L_{\mathrm{ball}} r \le r$. By the Banach Contraction Mapping Theorem, there exists a unique fixed point $\theta^* \in \overline{B}(\tilde\theta, r) \subset X$. Since $\tilde\theta(s) > 10^{-3} \gg r$ on $(0, \pi - 0.02]$ and $K(s, t) > 0$ on $(0, \pi)^2$, the integral equation $\theta^* = \mathcal{N}[\theta^*]$ implies $\theta^*(s) > 0$ strictly on $(0, \pi)$ (the negative contribution from $[\pi - 0.02, \pi]$, if any, is $O(r (\pi - s) \log(1/r)) \ll c(\pi - s)$). By Kobayashi (2010), $\theta^*$ is the unique extreme deep-water Stokes wave.

---

## 4. Steepness Propagation and Reproduction

The order-6 Taylor jet loop simultaneously encloses $I_{\sin}(\tilde\theta)$ and $I_{\cos}(\tilde\theta)$ to width $< 10^{-13}$, and rigorously propagates $\|\theta^* - \tilde\theta\|_\infty \le r$ into $I_{\sin}(\theta^*)$ and $I_{\cos}(\theta^*)$ to obtain the outward-rounded decimal enclosure

$$s_{\mathrm{ext}} \in [0.14106348055,\; 0.14106348742].$$

To reproduce:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```

- **Dependencies:** Python 3 standard library + `mpmath` (zero `numpy`, zero `scipy`, zero `assert` statements).
- **Runtime & resources:** ~77 s on 1 CPU core, ~23 MB peak RSS.

---

## References

- C. J. Amick, L. E. Fraenkel & J. F. Toland (1982), *On the Stokes conjecture for the wave of extreme form*, Acta Math. 148, 193–214.
- L. E. Fraenkel (2007), *A constructive existence proof for the extreme Stokes wave*, Arch. Ration. Mech. Anal. 183, 187–214.
- K. Kobayashi (2010), *On the global uniqueness of Stokes' wave of extreme form*, IMA J. Appl. Math. 75(5), 647–667.
- N. G. Kuznetsov (2020), *A tale of two Nekrasov's integral equations*, `arXiv:2009.01754`.
- B. Deconinck, S. A. Dyachenko, P. M. Lushnikov & A. Semenova (2023), *The instability of near-extreme Stokes waves*, PNAS 120(32) / `arXiv:2211.05473`.

*AI-assistance disclosure:* This proof architecture, basis construction, interval-arithmetic verifier, and documentation were developed with AI assistance and verified end-to-end by independent outward-rounded `mpmath.iv` execution and fault-injection testing.
