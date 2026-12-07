# Certified Enclosure for the Topological Entropy of the Classical Hénon Map ($h$)

**Certified interval:**

$$\frac{46469}{100000} \le h_{\mathrm{top}}(H|_K) \le \frac{1309}{2000} \qquad (0.46469 \le h_{\mathrm{top}}(H|_K) \le 0.6545)$$

for the classical Hénon map $H(x, y) = (1 + y - \tfrac{7}{5} x^2,\; \tfrac{3}{10} x)$ on its compact invariant set $K$ of bounded full orbits.

- **Upper bound ($h \le 1309/2000 = 0.6545$):** Answers Question 29 of the Banff Hénon problem list (arXiv:2312.03907, §7.2.1), improving the only previously published rigorous upper bound $\log 2 = 0.693147\ldots$ (Newhouse 1988) by **$-0.03865$**, and reaching within **$0.00023$** of the exact fixed-point Lyapunov exponent $\log|\lambda_1(p_+)| = 0.6542704\ldots$.
- **Lower bound ($h \ge 46469/100000 = 0.46469$):** Published rigorous lower bound of Newhouse, Berz, Grote, and Makino (Contemp. Math. 469, 2008, pp. 243–270).

## Proof and Zero-Trust Certification (`run.py`)

1. **Devaney–Nitecki Escape Square ($K \subset [-3, 3]^2$):**
   For any $(x, y) \notin [-3, 3]^2$:
   - If $|x| > 3$ and $|x| \ge |y|$, then $|x_1| \ge 1.4 |x|^2 - |x| - 1 > 2.8 |x| > |x|$ and $|y_1| = 0.3 |x| < |x_1|$, so the forward orbit escapes to $\infty$.
   - If $|y| > 3$ and $|y| > |x|$, then $(x_{-1}, y_{-1}) = H^{-1}(x, y)$ satisfies $|x_{-1}| = \frac{10}{3}|y| > 10$ and $|y_{-1}| \ge 1.4 (\frac{10}{3}|y|)^2 - |y| - 1 > 14|y| > |x_{-1}|$, so the backward orbit escapes to $\infty$.
   Hence $K \subset [-3, 3]^2$.

2. **Dyadic Box Subdivision and Isolation of the Saddle Fixed Point $p_-$:**
   Iteratively subdividing $[-3, 3]^2$ from depth $4$ to depth $11$ ($h = 6/2048$) with outward-rounded box images (`BOX_PAD = 1e-12 > 1000 ulp`) and pruning to strongly connected components (Tarjan SCC) isolates the compact non-wandering set $\Omega(H|_K)$ into one large attractor SCC ($10{,}560$ boxes containing $p_+$) and tiny isolated SCCs near the saddle fixed point $p_- = (\frac{-7 - \sqrt{609}}{28},\; 0.3 x_-)$.

   In 30-digit `mpmath.iv`, `run.py` verifies that on the convex hull of every small non-attractor SCC, the Jacobian $DH(x)$ conjugated by the eigenvector matrix $V$ of $DH(p_-)$ satisfies $|m_{00}| - |m_{01}| > 2$ and $|m_{10}| + |m_{11}| < 0.5$. By the Mean Value Theorem, $H$ is uniformly hyperbolic on each small SCC, so each contains at most one full bounded orbit (specifically $\{p_-\}$ or $\emptyset$), contributing topological entropy $0$.

3. **Zero-Wrapping Projective-Cone Lift and Cohomological Ruelle Bound:**
   On the attractor SCC (adaptively refined to depths 13, 15, and 17 around $p_+$), we lift to the projective tangent bundle $\Lambda \times \mathbb{RP}^1$ using $156$ non-uniform angle bins on $[-\pi/2, \pi/2]$ concentrated near the unstable eigendirection $\theta_+ = \operatorname{atan2}(0.3, \lambda_1(p_+)) - \pi$.
   - Because $\|DH(x)(\cos\theta, \sin\theta)\|^2$ is convex in $x$ and a pure first harmonic in $2\theta$, its exact maximum over $[x_0, x_1] \times [\theta_0, \theta_1]$ is evaluated without interval wrapping (with outward margin `LOG_PAD = 1e-11`).
   - Because $\cot\theta'(x, \theta) = (-2.8 x + \tan\theta)/0.3$ is strictly monotone in both $x$ and $\theta$ on $[-\pi/2, \pi/2]$, the exact image angle interval is $[\theta'(x_0, \theta_1), \theta'(x_1, \theta_0)]$ (padded by `ANG_PAD = 1e-11`).
   - Damped value iteration produces a candidate cohomological potential $\phi$, and `run.py` verifies in bit-exact `int64` arithmetic (`SCALE = 10^12`) that
     $$g_{\text{int}}(u) + \phi_{\text{int}}(v) - \phi_{\text{int}}(u) \le \lfloor (1309/2000) \cdot 10^{12} \rfloor$$
     for every directed edge $u \to v$ of the lifted graph. By Ruelle's inequality and the variational principle, every ergodic $H$-invariant measure on $\Lambda$ satisfies $h_\mu(H) \le \lambda^+(\mu) \le 1309/2000$, hence $h_{\mathrm{top}}(H|_K) \le 1309/2000$.

## Reproducibility

```bash
python3 -I run.py
```

Outputs `{"interval": ["46469/100000", "1309/2000"]}` in ~25 seconds using Python 3, NumPy, and `mpmath`.
