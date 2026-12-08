# Certified Upper Bound $T_c \le 1.086$ on the 2D XY Model BKT Transition Temperature

## Certified Result

We prove rigorously that the Berezinskii–Kosterlitz–Thouless (BKT) transition temperature $T_c = 1/\beta_c$ of the nearest-neighbour classical XY (plane-rotor) model $H = -\sum_{\langle u, v \rangle} \sigma_u \cdot \sigma_v$ on $\mathbb{Z}^2$ satisfies

$$T_c \in \left[0,\; \frac{543}{500}\right] = [0,\; 1.086] \qquad \left(\beta_c \ge \frac{500}{543} = 0.92081031\ldots\right).$$

This strictly improves the 46-year-old Aizenman–Simon (1980) rigorous upper bound $T_c \le 1/\ln(1 + \sqrt{2}) = 1.13459265\ldots$ by **`-0.04859`**.

---

## 1. Lieb–Rivasseau (1980) Finite-Volume Exponential-Decay Criterion

In complex spin notation $s_u = e^{i\theta_u}$ ($\sigma_u \cdot \sigma_v = \operatorname{Re}(\bar s_u s_v) = \frac{1}{2}(\bar s_u s_v + s_u \bar s_v)$), the Gibbs weight $\exp(\beta \sum_{\langle u,v \rangle} \cos(\theta_u - \theta_v)) = \prod_{\langle u,v \rangle} \exp(\frac{\beta}{2}\bar s_u s_v)\exp(\frac{\beta}{2} s_u \bar s_v)$ admits the directed-graph representation of Lieb (1980) and Rivasseau (1980). By **Lieb (1980)** and **Rivasseau (1980)** (*Lieb's correlation inequality for plane rotors*, Commun. Math. Phys. 77, 145–147), for any finite box $B \subset \mathbb{Z}^2$ containing the origin $0$ and any site $x \notin B$,
$$\langle \sigma_0 \cdot \sigma_x \rangle_{\mathbb{Z}^2, \beta} \le \frac{\beta}{2} \sum_{\langle y, z \rangle \in \partial B} \langle \sigma_0 \cdot \sigma_y \rangle_{B, \beta} \, \langle \sigma_z \cdot \sigma_x \rangle_{\mathbb{Z}^2, \beta},$$
where $\partial B = \{\langle y, z \rangle : y \in B,\; z \in \mathbb{Z}^2 \setminus B\}$ is the edge boundary of $B$ and $\langle \cdot \rangle_{B, \beta}$ denotes the free-boundary Gibbs expectation on $B$.

Iterating this inequality along translates of $B$ shows that whenever
$$\phi_\beta(B) := \frac{\beta}{2} \sum_{\langle y, z \rangle \in \partial B} \langle \sigma_0 \cdot \sigma_y \rangle_{B, \beta} < 1,$$
every site $x \in \mathbb{Z}^2$ satisfies $\langle \sigma_0 \cdot \sigma_x \rangle_{\mathbb{Z}^2, \beta} \le \phi_\beta(B)^{\lfloor \|x\|_\infty / (r + 1) \rfloor}$ (for $B = [-r, r]^2$), proving exponential decay of two-point correlations at $\beta$, hence $\beta_c \ge \beta$ and $T_c = 1/\beta_c \le 1/\beta$.

---

## 2. Exact Dual-Height Representation & Two-Line Mod-$q$ Rigorous Enclosure

Take $B = [-4, 4]^2$ ($9 \times 9$ box, $P \times P = 8 \times 8$ plaquettes, $r = 4$, $4 \times 9 = 36$ boundary edges). Expanding each bond weight via the Fourier–Bessel identity
$$e^{\beta \cos(\theta_u - \theta_v)} = \sum_{n \in \mathbb{Z}} I_{|n|}(\beta) \, e^{i n (\theta_u - \theta_v)}$$
and integrating over all vertex angles $\theta_u \in [0, 2\pi)$ enforces Kirchhoff's current law at every vertex. Parameterizing divergence-free bond currents on the planar box $B$ by dual integer plaquette heights $h \in \mathbb{Z}^{64}$ (with exterior height fixed to $0$) yields strictly positive sums:
$$Z_B(\beta) = \sum_{h \in \mathbb{Z}^{64}} w_0(h), \qquad N_y(\beta) := Z_B(\beta)\,\langle \sigma_0 \cdot \sigma_y \rangle_{B, \beta} = \sum_{h \in \mathbb{Z}^{64}} w_y(h),$$
where $w_y(h)$ shifts the bond current by $+1$ along any primal lattice path $\gamma_y$ from $0$ to $y$.

Fix $H = 3$ and $q = 2H + 1 = 7$. Because every Bessel weight $I_{|n|}(\beta) > 0$:
1. **Exact lower bound on $Z_B(\beta)$:** Dropping all configurations with $\max_p |h_p| > H$ strictly decreases the positive sum:
   $$Z_B(\beta) \ge Z_{\mathrm{trunc}}(H) := \sum_{h \in \{-H, \dots, H\}^{64}} w_0(h).$$
2. **Exact upper bound on $N_y(\beta)$:** Every $h \in \mathbb{Z}^{64}$ projects to $\bar h = h \bmod q \in \mathbb{Z}_q^{64}$, and on every bond $e = (p, p')$ we have $h_p - h_{p'} = (\bar h_p - \bar h_{p'} \bmod q) + r_e q$ for some $r_e \in \mathbb{Z}$. Summing over independent integer lifts $(r_e)_{e \in E(B)} \in \mathbb{Z}^{|E(B)|}$ (dropping cycle constraints) strictly increases the positive sum:
   $$N_y(\beta) \le N_y^{(q)} := \sum_{\bar h \in \mathbb{Z}_q^{64}} \widetilde{w}_y^{(q)}(\bar h), \qquad \widetilde{I}_m(\beta) := \sum_{r \in \mathbb{Z}} I_{|m + r q|}(\beta).$$
3. **Combined exact correlation upper bound (zero tail heuristics):**
   $$\langle \sigma_0 \cdot \sigma_y \rangle_{B, \beta} = \frac{N_y(\beta)}{Z_B(\beta)} \le \frac{N_y^{(q)}}{Z_{\mathrm{trunc}}(H)}.$$

---

## 3. First-Principles `mpmath.iv` Bessel & Higham Transfer-Matrix Certification

1. **Bessel enclosures:** `run.py` encloses every $I_k(\beta)$ from first principles in 35-digit `mpmath.iv` using the exact power series $I_k(\beta) = \sum_{m=0}^{27} \frac{(\beta/2)^{k+2m}}{m!(k+m)!}$ plus its exact geometric remainder, and encloses every infinite sum $\widetilde{I}_m(\beta)$ using the exact bound $I_n(\beta) \le \frac{(\beta/2)^n}{n!} e^{\beta^2/4}$.
2. **Positive sequential transfer matrix:** Both $Z_{\mathrm{trunc}}(H)$ and $N_y^{(q)}$ (for all 5 $D_4$-inequivalent boundary sites $y$ with multiplicities $(4, 8, 8, 8, 8)$, summing to $36$) are evaluated by sequential single-plaquette contractions on $q^8 = 5\,764\,801$ states with exact power-of-2 column rescaling (zero rounding error) and explicit Higham (2002) Theorems 3.1 & 3.4 multiplicative factors $(1 \pm \gamma_q)$, $(1 \pm u)$, $(1 \pm \gamma_{q^8})$ and subnormal underflow tracking ($\eta_{\min} = 2^{-1074}$).
3. **Certified result at $\beta = 500/543$ ($T = 543/500 = 1.086$):**
   $$\phi_\beta(B) \le 0.9958443929 < 1 \qquad (\text{margin } 4.156 \times 10^{-3}),$$
   proving $T_c \le 543/500 = 1.086$.

---

## Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```

- **Dependencies:** Python 3.12 standard library + `numpy==2.5.2` + `mpmath==1.3.0` (zero `scipy`, zero `assert` statements).
- **Runtime & resources:** `3.48 s` on 1 CPU core, `236.3 MiB` max RSS (`113.3 MiB` peak memory footprint).

---

## References

- M. Aizenman & B. Simon (1980), *A comparison of plane rotor and Ising models*, Phys. Lett. A 76, 281–282.
- B. Simon (1980), *Correlation inequalities and the decay of correlations in ferromagnets*, Commun. Math. Phys. 77, 111–126.
- E. H. Lieb (1980), *A refinement of Simon's correlation inequality*, Commun. Math. Phys. 77, 127–135.
- V. Rivasseau (1980), *Lieb's correlation inequality for plane rotors*, Commun. Math. Phys. 77, 145–147.
- N. J. Higham (2002), *Accuracy and Stability of Numerical Algorithms* (2nd ed., SIAM), Theorems 3.1 & 3.4.

*AI-assistance disclosure:* This mod-$q$ dual-height enclosure, Higham positive transfer-matrix verifier, and documentation were developed with AI assistance and verified end-to-end by outward-rounded `mpmath.iv` execution and blind fault-injection testing.
