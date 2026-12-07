# Certified Enclosure for the Topological Entropy of the Classical Hénon Map ($h$)

**Certified interval:**

$$\frac{46469}{100000} \le h_{\mathrm{top}}(H|_K) \le \frac{1309}{2000} \qquad (0.46469 \le h_{\mathrm{top}}(H|_K) \le 0.6545)$$

for the classical Hénon map $H(x, y) = (1 + y - \tfrac{7}{5} x^2,\; \tfrac{3}{10} x)$ on its compact invariant set $K$ of bounded full orbits.

- **Upper bound ($h \le 1309/2000 = 0.6545$):** Addresses Question 29 of the 2023 Banff Hénon open-problem list (Berger et al., `arXiv:2312.03907`), improving Newhouse's (1988) published rigorous upper bound $\log 2 \approx 0.693147$ by **$-0.038647$** and closing **$99.41\%$** of the gap from $\log 2$ to the positive-saddle fixed-point Lyapunov barrier $\log|\lambda_1(p_+)| \approx 0.6542706$. While Anikushin and Romanov (2025, `arXiv:2503.11150`) obtained a numerical adapted-metric / max-cycle-weight estimate around $0.65427$, our contribution is a **rigorously certified** (exact integer/dyadic spatial graph + 30-digit directed `mpmath.iv` projective-cone lift + exact integer cohomological inequality) upper bound covering all entropy-bearing recurrent components.
- **Lower bound ($h \ge 46469/100000 = 0.46469$):** Published rigorous lower bound of Newhouse, Berz, Grote, and Makino (Contemp. Math. 469, 2008, pp. 243–270).

## Proof and Zero-Trust Certification (`run.py`)

1. **Devaney–Nitecki Escape Square ($K \subset [-3, 3]^2$):**
   For any $(x, y) \notin [-3, 3]^2$:
   - If $|x| > 3$ and $|x| \ge |y|$, then $|x_1| \ge 1.4 |x|^2 - |x| - 1 > 2.8 |x| > |x|$ and $|y_1| = 0.3 |x| < |x_1|$, so the forward orbit escapes to $\infty$.
   - If $|y| > 3$ and $|y| > |x|$, then $(x_{-1}, y_{-1}) = H^{-1}(x, y)$ satisfies $|x_{-1}| = \frac{10}{3}|y| > 10$ and $|y_{-1}| \ge 1.4 (\frac{10}{3}|y|)^2 - |y| - 1 > 14|y| > |x_{-1}|$, so the backward orbit escapes to $\infty$.
   Hence $K \subset [-3, 3]^2$.

2. **Exact Integer/Dyadic Box Subdivision, SCC Pruning (Variational Principle & Poincaré Recurrence), and Isolation of $p_-$:**
   Iteratively subdividing $[-3, 3]^2$ from depth $4$ to depth $11$ ($h = 6/2048$) using **exact integer/dyadic arithmetic** on $H(x, y) = (1 + y - \tfrac{7}{5} x^2, \tfrac{3}{10} x)$ (zero floating-point rounding and zero heuristic box padding) and pruning to strongly connected components (Tarjan SCC) isolates the recurrent cover into one large attractor SCC ($10{,}560$ boxes containing $p_+$) and two tiny isolated SCCs (sizes $3$ and $1$) near the saddle fixed point $p_- = (\frac{-7 - \sqrt{609}}{28},\; 0.3 x_-)$.

   *Why SCC pruning suffices for topological entropy despite transient connecting orbits:* By the variational principle, $h_{\mathrm{top}}(H|_K) = \sup_\mu h_\mu(H)$ over all ergodic $H$-invariant Borel probability measures $\mu$ supported on $K$. By Poincaré recurrence, $\mu$-almost every point returns infinitely often to every positive-measure open set (and hence to every positive-measure cover box it visits). Consequently, $\mu$-almost every orbit remains within a single strongly connected component of the outer-approximating directed box graph, so each ergodic measure $\mu$ is supported inside a single SCC. Transient or heteroclinic orbits connecting distinct SCCs carry zero invariant measure and do not affect $h_{\mathrm{top}}(H|_K) = \max_C h_{\mathrm{top}}(H|_{K \cap C})$.

   In 30-digit `mpmath.iv` with exact rational box endpoints, `run.py` verifies that on the convex hull of every small non-attractor SCC, the Jacobian $DH(x)$ conjugated by the eigenvector matrix $V$ of $DH(p_-)$ satisfies $|m_{00}| - |m_{01}| > 2$ and $|m_{10}| + |m_{11}| < 0.5$. By the Mean Value Theorem, $H$ is uniformly hyperbolic on each small SCC, so each contains at most one full bounded orbit (specifically $\{p_-\}$ or $\emptyset$), contributing topological entropy $0$.

3. **30-Digit `mpmath.iv` Projective-Cone Lift and Exact Integer Cohomological Ruelle Bound:**
   On the attractor SCC (adaptively refined in exact dyadic coordinates on the $2^{17}$ grid to depths $13$, $15$, and $17$ around $p_+$), we lift to the projective tangent bundle $\Lambda \times \mathbb{RP}^1$ using $159$ non-uniform exact-rational angle bins on $[-\pi/2, \pi/2]$ (including exact $0$) concentrated near the unstable eigendirection $\theta_+ = \mathrm{atan2}(0.3, \lambda_1(p_+)) - \pi$. The certified verifier imports zero `math` functions (zero `libm` trig/log and zero heuristic angle/log padding):
   - Because $\|DH(x)(\cos\theta, \sin\theta)\|^2$ is convex in $x$ and a pure first harmonic in $2\theta$, its upper bound over $[x_0, x_1] \times [\theta_a, \theta_{a+1}]$ is evaluated rigorously in 30-digit directed `mpmath.iv` arithmetic (checking endpoints and the analytical global harmonic maximum whenever the `mpmath.iv` critical angle intersects the bin), yielding exact integer weights $g_{\mathrm{int}}(u) \ge \lceil S \cdot \sup \log\|DH(x) v(\theta)\| \rceil$ via directed `mpmath.iv.log`.
   - Because $\cot\theta'(x, \theta) = (-2.8 x + \tan\theta)/0.3$ is strictly monotone in both $x$ and $\theta$ on $(-\pi/2, \pi/2)$, the image cotangent interval is enclosed rigorously in 30-digit `mpmath.iv` and matched against the precomputed `mpmath.iv` cotangent enclosures of all bins (handling $\theta = \pm\pi/2$ and $\theta' \equiv 0 \pmod{\pi}$ explicitly).
   - Untrusted float64 damped value iteration proposes a candidate cohomological potential $\phi$. After explicit finiteness (`np.all(np.isfinite(...))`) and `int64` overflow checks (`< 2^{58}`), `run.py` verifies in exact `int64` arithmetic (`SCALE = 10^{12}`) that
     $$g_{\mathrm{int}}(u) + \phi_{\mathrm{int}}(v) - \phi_{\mathrm{int}}(u) \le \left\lfloor \frac{1309}{2000} \cdot 10^{12} \right\rfloor$$
     for every directed edge $u \to v$ of the lifted graph. By Ruelle's inequality and the variational principle, every ergodic $H$-invariant measure on $\Lambda$ satisfies $h_\mu(H) \le \lambda^+(\mu) \le 1309/2000$, hence $h_{\mathrm{top}}(H|_K) \le 1309/2000$.

## Reproducibility

```bash
python3 -I run.py
```

- **Script size:** `run.py` is `23,425` bytes of pure Python (zero data blobs, zero `math` imports).
- **Output:** `{"interval": ["46469/100000", "1309/2000"]}`
- **Timed execution (`/usr/bin/time -l python3 -I run.py`):** `26.37 s` wall time, `1,499,955,200` bytes (`1.50 GB`) maximum resident set size (`1.47 GB` peak memory footprint) using Python 3, NumPy, and `mpmath`.

## References

1. M. Hénon, "A two-dimensional mapping with a strange attractor," *Communications in Mathematical Physics* **50**(1), 69–77 (1976).
2. D. Ruelle, "An inequality for the entropy of differentiable maps," *Boletim da Sociedade Brasileira de Matemática* **9**(1), 83–87 (1978).
3. R. L. Devaney and Z. Nitecki, "Shift automorphisms in the Hénon mapping," *Communications in Mathematical Physics* **67**(2), 137–146 (1979).
4. S. E. Newhouse, "Entropy and volume," *Ergodic Theory and Dynamical Systems* **8**(3), 283–299 (1988).
5. S. Newhouse, M. Berz, J. Grote, and K. Makino, "On the estimation of topological entropy on surfaces," *Contemporary Mathematics* **469**, 243–270 (2008).
6. P. Berger, E. Bedford, F. Bianchi, X. Buff, S. Crovisier, T.-C. Dinh, R. Dujardin, C. Favre, T. Firsova, P. Ingram, Y. Ishii, L. Palmisano, E. Pujals, J. Raissy, S. Štimac, and G. Vigny, "Hénon maps: a list of open problems," `arXiv:2312.03907` [math.DS] (2023), Question 29.
7. M. Anikushin and A. Romanov, "Robust upper estimates for topological entropy via nonlinear constrained optimization over adapted metrics," `arXiv:2503.11150` [math.DS, math.OC] (2025).
