# Certified Enclosure for the Hausdorff Dimension of the Classical Lorenz Attractor

This submission rigorously certifies the Hausdorff dimension $d = \dim_H(\Lambda)$ of the classical Lorenz attractor $\Lambda = \overline{W^u(0)}$ ($\sigma = 10$, $\rho = 28$, $\beta = 8/3$):

$$\frac{2053}{1000} \le \dim_H(\Lambda) \le \frac{2401313}{1000000} \qquad \text{(i.e., } 2.053 \le d \le 2.401313\text{)}.$$

The standalone verifier `run.py` (`~40 KB`, zero embedded certificate blobs) runs from first principles using only Python's standard library, `numpy`, and `mpmath`.

---

## Proof Overview

### 1. Stable-Aligned Poincaré Geometry & Global Injective Chart on $x \in [-2, 8]$
On $\Sigma = \{(x, y, z) \in \mathbb{R}^3 : z = 27\}$, we define the linear coordinate $u = x + \alpha y$ ($\alpha = 2.6$ exact IEEE-754 binary float, `Fraction(2.6)`) and curved coordinate $v = y - P(x)$ with exact dyadic cubic

$$P(x) = -\frac{89}{65536}x^3 + \frac{4437}{65536}x^2 + \frac{70577}{65536}x - \frac{307295}{65536}, \qquad |v| \le \frac{1}{16}.$$

`run.py` verifies in outward-rounded IEEE-754 interval arithmetic on every slice of all $K = 16$ pairwise-disjoint dyadic bins $B_0, \dots, B_{15}$ (`u`-intervals in exact multiples of $1/128$, mirrored to $W_-$ by Lorenz symmetry $S(x, y, z) = (-x, -y, z)$) that:
- $1 + \alpha P'(x) > 0$ everywhere on $x \in [-2, 8]$, and both all 16 bins and all counted return images lie strictly inside $x \in [-2, 8]$ (and inside Tucker's return section $[-6.5, 6.5]^2 \times \{27\}$), certifying that $(x, y) \mapsto (u, v)$ is a global $C^\infty$ diffeomorphism on the domain;
- every bin lies strictly in the right wing $W_+ = \{y - \frac{3}{2}x < 0\}$ (strictly disjoint from its mirror $-B_i \subset W_-$);
- the covering parallelotope geometry accounts for the residual $u$-leakage $|Q_{11} + \alpha Q_{21}|\, r_1$ and outward-rounded half-splits.

### 2. Validated 10th-Order Lohner QR Integration & Strict First-Return Injectivity
Every boundary segment and interior sub-parallelotope is integrated through a full return to $\Sigma = \{z = 27\}$ using a validated 10th-order Lohner QR Taylor ODE + QR-factored $3\times 3$ variational integrator with two-sided Taylor remainder `[dt_rem_lo, dt_rem_hi]`, tight variational rough enclosure $I + [-\varepsilon, \varepsilon]$, outward-rounded return-time accumulation `tau_hi`, and rigorous Neumann-series QR change-of-basis bounds: writing $E = Q^\top Q - I$ ($e_\infty = \|E\|_\infty < 10^{-12}$), we have $Q^{-1} - Q^\top = [(I + E)^{-1} - I] Q^\top$, so for $r_{\text{approx}} = Q^\top x$, $\|r_{\text{true}} - r_{\text{approx}}\|_\infty \le \frac{e_\infty}{1 - e_\infty}\|r_{\text{approx}}\|_\infty$.

To certify **strict first-return injectivity** (zero missed earlier downward crossings of $z = 27$), `run.py` enforces a 3-phase check on the rigorous rough trajectory enclosure $[b_x, b_y, b_z]$ at **every** ODE step:
- **Phase 0 (departure):** $\mathrm{d}z/\mathrm{d}t < 0$ strictly on $[b_x, b_y, b_z]$ until $z_{\text{post}} < 27$.
- **Phase 1 (below $\Sigma$ / rising):** whenever $b_{z,\text{hi}} \ge 27$, $\mathrm{d}z/\mathrm{d}t > 0$ strictly on $[b_x, b_y, b_z]$ (only an upward crossing can occur, never downward) until $z_{\text{post}} > 27$.
- **Phase 2 (above $\Sigma$):** strictly $b_{z,\text{lo}} > 27$ until $b_{z,\text{lo}} \le 27$ triggers the sub-stepped ($\Delta t_{\text{sub}} = 0.001$) MVT flow-projected section intersection (with MVT derivative enclosed on the hull of rough-enclosure and projected $x$ coordinates) with $\mathrm{d}z/\mathrm{d}t < 0$ strictly certified on every crossing step.

This certifies strict $v$-band self-containment ($|v(R(p))| < 1/16$ via adaptive refinement), strict wing separation, $30$ directed strict horizontal covering edges $B_i \to B_j$, and direct 50-digit `mpmath.iv` Liouville–Frobenius lower bounds $\mu_{ij} \le \min |\det DR| / \|DR\|_F$.

### 3. Six-Step Backward-Survivor Dimension-Transfer Proof & Attractor Membership
Let $\mathcal{B} = \bigcup_{i=0}^{15} (B_i \cup (-B_i))$, let $A \in \{0, 1\}^{16 \times 16}$ be the certified covering adjacency matrix, and let $M(s)_{ij} = A_{ij} \mu_{ij}^s$.

1. **Admissible finite backward itineraries & horizontal crossing:** For any finite admissible backward word $\omega = (i_k, \dots, i_1, i_0)$ ($A_{i_m, i_{m-1}} = 1$), define the backward cylinder $C(\omega) = B_{i_0} \cap R(B_{i_1}) \cap \dots \cap R^k(B_{i_k})$ (with mirror $-B_i$ under $S$). By induction on $k$, strict horizontal covering and $|v(R(B_i))| < 1/16$ ensure $C(\omega)$ is compact and crosses $B_{i_0}$ horizontally.
2. **Nonempty compact vertical-slice intersection:** For every $i_0$ in the active strongly connected component (SCC) and every vertical slice $\ell_u = \{u = u_0\} \cap B_{i_0}$, each $C(\omega) \cap \ell_u$ is nonempty and compact. Hence the backward-survivor slice $E_\ell = \bigcap_{k \ge 0} \bigcup_{|\omega|=k} (C(\omega) \cap \ell_u)$ is nonempty and compact, and every $p \in E_\ell$ belongs to the backward-survivor set $\mathcal{S} = \bigcap_{n \ge 0} R^n(\mathcal{B})$.
3. **Attractor membership ($\mathcal{S} \subset \Lambda = \overline{W^u(0)}$):** By Tucker (2002, Theorem 1.1) and its formal Isabelle/HOL verification by Immler (2018, *J. Automated Reasoning*, DOI `10.1007/s10817-017-9448-y`, Theorem 1), there is a compact forward-invariant trapping region $N \subset \Sigma = \{z = 27\}$ around the attractor branch such that $\Lambda \cap \Sigma = \overline{W^u(0)} \cap \Sigma = \bigcap_{n \ge 0} R^n(N)$. Every point $p \in \mathcal{S}$ lies in $R(\mathcal{B}) \subset \{|v| < 0.005,\; x \in [-0.7, 6.3]\} \subset N$ and has an infinite backward orbit inside $R(\mathcal{B}) \subset N$, hence $p \in \bigcap_{n \ge 0} R^n(N) = \Lambda \cap \Sigma$.
4. **Uniform cylinder separation via $(1 - \delta)\mu_{ij}$:** By compactness of $\mathcal{B}$, injectivity of $R$ on $\mathcal{B}$ (ODE uniqueness + 3-phase first-return certification), and uniform continuity of $DR$ on $\mathcal{B}$, for any $\delta > 0$ there exists $r_0(\delta) > 0$ such that $\|R(p) - R(q)\| \ge (1 - \delta)\mu_{ij}\|p - q\|$ whenever $p, q \in B_i$ satisfy $\|p - q\| \le r_0(\delta)$ and $R(p), R(q) \in B_j$, while pairs with $\|p - q\| > r_0(\delta)$ satisfy $\|R(p) - R(q)\| \ge \gamma(\delta) > 0$. By induction, any two distinct rank-$k$ cylinders $C(\omega), C(\omega')$ in $B_{i_0}$ are separated by at least $c_0 \prod_{m=1}^r (1 - \delta)\mu_{i_m, i_{m-1}}$, where $r$ is the first index at which $\omega$ and $\omega'$ diverge.
5. **Left Perron eigenvector & Frostman bound:** `run.py` certifies $(M(s_0) v)_i \ge (1 + 10^{-4}) v_i$ for a strictly positive vector $v > 0$ at $s_0 = 53/1000$ in 50-digit `mpmath.iv`. Choosing $\delta > 0$ so $(1 - \delta)^{s_0} > (1 + 10^{-4})^{-1}$ gives $\rho(M_\delta(s_0)) \ge 1$. On the active SCC, Perron–Frobenius gives a strictly positive **left** eigenvector $w^\top M_\delta(s_0) = \rho w^\top$ ($\rho \ge 1$), defining a Markov probability measure $\nu_\ell$ on $E_\ell$ with cylinder weights $\nu_\ell(C(\omega)) = \frac{w_{i_k}}{w_{i_0} \rho^k} \prod_{m=1}^k ((1-\delta)\mu_{i_m, i_{m-1}})^{s_0}$. Any ball $B_r(p)$ intersects at most a bounded number of maximal cylinders whose separation scales as $\sim r$, yielding the Frostman bound $\nu_\ell(B_r(p)) \le C r^{s_0}$ and hence $\dim_H(E_\ell) \ge s_0$.
6. **Marstrand slicing & flow-box diffeomorphism:** By Marstrand's Slicing Theorem (1954), $\dim_H(\mathcal{S}) \ge 1 + s_0$; since $\Sigma$ is strictly transverse to the Lorenz vector field ($F_z < 0$ on $\mathcal{B}$), the local flow-box diffeomorphism $(p, t) \mapsto \phi_t(p)$ yields $\dim_H(\Lambda) \ge 2 + s_0 = 2053/1000$.

### 4. Upper Bound
Verifies in 50-digit `mpmath.iv` that Leonov's (2002) exact global Lyapunov dimension at the origin satisfies $d_L(0) = 2.40131276358\dots < 2401313/1000000$.

---

## Execution

```bash
python3 -I run.py
```

Prints `{"interval": ["2053/1000", "2401313/1000000"]}`.
