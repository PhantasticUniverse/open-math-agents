# Certified Upper Bound $h_{\mathrm{top}}(H|_K) \le 0.6671 < \log 2$ for the Classical Hénon Map

## Certified Result

We prove rigorously that the topological entropy $h = h_{\mathrm{top}}(H|_K)$ of the classical Hénon diffeomorphism
$$H(x, y) = \left(1 + y - \frac{7}{5} x^2,\; \frac{3}{10} x\right)$$
on its entire compact set $K = \{z \in \mathbb{R}^2 : \{H^n(z)\}_{n \in \mathbb{Z}} \text{ is bounded}\}$ satisfies

$$h \in \left[\frac{46469}{100000},\; \frac{6671}{10000}\right] = [0.46469,\; 0.6671].$$

The lower endpoint $0.46469$ is the published rigorous bound of Newhouse, Berz, Grote & Makino (2008). The upper endpoint **$0.6671$** provides the first rigorous upper bound strictly below Newhouse's 1988 quadratic-map bound $\log 2 \approx 0.693147$ on the full bounded invariant set $K$ (improving by **`-0.0260`** and answering Banff Open Problem #29, `arXiv:2312.03907` §7.2.1).

---

## 1. Exact Rational Trapping Square $K \subset [-9/4, 9/4]^2$

Set $a = 7/5$, $b = 3/10$, and $R = 9/4 = 2.25$. Stage 1 of `run.py` verifies in exact `fractions.Fraction` arithmetic that every point outside $[-R, R]^2$ escapes to infinity either forward or backward:
- **Forward cone ($|x_n| \ge R,\; |x_n| \ge |y_n|$):**
  $$|x_{n+1}| = |1 + y_n - a x_n^2| \ge \left(a R - 1 - \frac{1}{R}\right)|x_n| = \frac{307}{180}|x_n| > \frac{3}{2}|x_n|, \qquad |y_{n+1}| = \frac{3}{10}|x_n| < |x_{n+1}|,$$
  so $|x_{n+k}| \ge (3/2)^k R \to \infty$ as $k \to +\infty$.
- **Backward cone ($|y_n| > R,\; |y_n| > |x_n|$):**
  $|x_{n-1}| = \frac{10}{3}|y_n|$ and
  $$|y_{n-1}| = |x_n - 1 + a x_{n-1}^2| \ge \left(\frac{a R}{b^2} - 1 - \frac{1}{R}\right)|y_n| = \frac{1208}{36}|y_n| > 33|y_n| > |x_{n-1}|,$$
  so $|y_{n-k}| \ge 33^k R \to \infty$ as $k \to +\infty$.

Hence $K \subset [-9/4, 9/4]^2$.

---

## 2. Rigorous Adaptive Outer Box Covering & SCC Decomposition

With dyadic grid spacing $h = 2R / M = 9 / 4096 = 9 \cdot 2^{-12}$ at $M = 2048$, every grid coordinate $x_i = -R + i h$ is an exact IEEE-754 binary64 dyadic rational. Starting from $M = 16$ and refining $2 \times 2$ through 8 levels to $M = 2048$, Stage 2 iteratively discards any box $B$ whose rigorous outward-rounded IEEE-754 interval forward image $H(B)$ or backward image $H^{-1}(B)$ misses all remaining active boxes. By invariance $H(K) = K = H^{-1}(K)$, the surviving $15\,991$ boxes rigorously cover $K$, and their outward-rounded transition graph $G = (\mathcal{B}, E)$ covers every orbit in $K$.

By the Variational Principle and ergodic decomposition,
$$h_{\mathrm{top}}(H|_K) = \sup_{\mu \in \mathcal{M}_H^{\mathrm{erg}}(K)} h_\mu(H).$$
For any ergodic $H$-invariant Borel probability measure $\mu$ on $K$, $\operatorname{supp}(\mu)$ is topologically transitive, so $\{u \in \mathcal{B} : B_u \cap \operatorname{supp}(\mu) \ne \emptyset\}$ is strongly connected in $G$ and lies inside a single recurrent strongly connected component (SCC) of $G$.

Stage 3 computes all recurrent SCCs via Tarjan's algorithm and finds exactly **3** recurrent SCCs:
- **Attractor SCC $C_0$:** $14\,410$ boxes,
- **Two isolated SCCs near the outer fixed point $p_- \approx (-1.13135, -0.33941)$:** $3$ boxes total, verified in exact `Fraction` arithmetic to satisfy $x \le -11/10 = -1.1$.

### Hyperbolic Isolation Lemma on $\{x \le -11/10\}$
If two full orbits $(z_n), (w_n)$ stay in $\{x \le -11/10\}$ for all $n \in \mathbb{Z}$, then $\delta_n = (\xi_n, \eta_n) = z_n - w_n$ satisfies $\xi_{n+1} = -a(x_n + u_n)\xi_n + \eta_n$, $\eta_{n+1} = b\xi_n$ with $\lambda_n := -a(x_n + u_n) \ge 2 \cdot \frac{7}{5} \cdot \frac{11}{10} = \frac{77}{25} = 3.08$:
- If $|\eta_n| \le |\xi_n|$: $|\xi_{n+1}| \ge (\frac{77}{25} - 1)|\xi_n| = 2.08|\xi_n|$ and $|\eta_{n+1}| = 0.3|\xi_n| < |\xi_{n+1}|$, so $|\xi_{n+k}| \ge (2.08)^k |\xi_n| \to \infty$ unless $\xi_n = 0$.
- If $|\eta_n| > |\xi_n|$: $|\xi_{n-1}| = \frac{10}{3}|\eta_n|$ and $|\eta_{n-1}| \ge (\frac{77}{25} - \frac{3}{10})|\xi_{n-1}| = \frac{139}{50}|\xi_{n-1}| = \frac{139}{15}|\eta_n| > 9.2|\eta_n| > |\xi_{n-1}|$, so $|\eta_{n-k}| \ge (9.2)^k |\eta_n| \to \infty$ unless $\eta_n = 0$.

Thus $K \cap \{x \le -11/10\}$ contains at most one point (namely $p_-$), so every ergodic measure supported in any SCC other than $C_0$ is $\delta_{p_-}$ with $h_{\delta_{p_-}}(H) = 0$.

---

## 3. Ruelle's Inequality & Projective-Bundle Dual Potential Certificate

For any ergodic measure $\mu$ supported in $C_0$, $|\det DH(z)| = 3/10 < 1$ implies $\lambda_1(\mu) + \lambda_2(\mu) = \log(3/10) < 0$, so at most one Lyapunov exponent is positive. By Ruelle's inequality (1978),
$$h_\mu(H) \le \max(0, \lambda_1(\mu)).$$

Stage 4 partitions the projective tangent space $\mathbb{RP}^1 = [0, \pi)$ into $M_\phi = 96$ sectors $I_\alpha = [\phi_\alpha, \phi_{\alpha+1}]$ using 30-digit `mpmath.iv` enclosures of $\cos\phi$, $\sin\phi$, and sector boundary normals $n_b = (-\sin\phi_b, \cos\phi_b)$. For every $(x\text{-column}, \alpha)$ pair in $C_0$, `run.py` computes in `mpmath.iv`:
- a rigorous upper bound $w_{\mathrm{hi}}(u, \alpha) \ge \sup_{x \in B_u, \phi \in I_\alpha} \log \|DH(x) v(\phi)\|_2$,
- rigorous projective image sectors $\beta$ via pure linear normal-sign tests ($w \cdot n_b \ge 0$ and $w \cdot n_{b+1} \le 0$, or reversed for $-w$; zero `atan2` calls), yielding a finite directed graph $\widehat{G}$ with $1\,383\,360$ nodes and $27\,814\,953$ edges.

An untrusted Value Iteration computes a finite `float64` potential $h : V(\widehat{G}) \to \mathbb{R}$, and `run.py` certifies with exact IEEE-754 outward rounding (`np.nextafter`) that **every** directed edge $(i \to j) \in \widehat{E}$ satisfies
$$w_{\mathrm{hi}}(i) + h(j) - h(i) \le 0.6670834678 \le \frac{6671}{10000}.$$
Telescoping along any length-$n$ orbit $(z_k, v_k)$ gives $\frac{1}{n}\log\|DH^n(z_0) v_0\|_2 \le \frac{6671}{10000} + \frac{\max h - \min h}{n} \to \frac{6671}{10000}$, proving $\lambda_1(\mu) \le 6671/10000$ for all $\mu$ supported in $C_0$, and hence $h_{\mathrm{top}}(H|_K) \le 6671/10000 < \log 2$.

---

## Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```

- **Dependencies:** Python 3.12 standard library + `numpy==2.5.2` + `mpmath==1.3.0` (zero `scipy`, zero `assert` statements).
- **Runtime & resources:** `23.2 s` on 1 CPU core, `646.9 MiB` max RSS (`539.6 MiB` peak memory footprint).

---

## References

- M. Hénon (1976), *A two-dimensional mapping with a strange attractor*, Commun. Math. Phys. 50, 69–77.
- D. Ruelle (1978), *An inequality for the entropy of differentiable maps*, Bol. Soc. Bras. Mat. 9, 83–87.
- R. Devaney & Z. Nitecki (1979), *Shift automorphisms in the Hénon mapping*, Commun. Math. Phys. 67, 137–146.
- S. Newhouse (1988), *Entropy and volume*, Ergodic Theory Dynam. Systems 8, 283–299.
- S. Newhouse, M. Berz, J. Grote & K. Makino (2008), *On the estimation of topological entropy on surfaces*, Contemp. Math. 469, 243–270.
- P. Berger et al. (2023), *Hénon maps: a list of open problems*, `arXiv:2312.03907` (§7.2.1, Question 29).

*AI-assistance disclosure:* This adaptive outer-covering SCC isolation proof, projective-bundle dual-potential verifier, and documentation were developed with AI assistance and verified end-to-end by outward-rounded `mpmath.iv` / IEEE-754 execution and blind fault-injection testing.
