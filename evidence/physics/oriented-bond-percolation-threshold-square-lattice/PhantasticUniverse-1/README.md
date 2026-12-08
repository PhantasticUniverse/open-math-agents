# Certified Lower Bound for the Critical Probability of 2D Oriented Bond Percolation

**Certified Interval:**
$$\frac{319}{500} \le p_c \le 1 \qquad \bigl(0.638 \le p_c \le 1\bigr)$$

This improves the refereed lower bound $p_c \ge 0.63328$ (Belitsky and Ritchie, *J. Stat. Phys.* **122** (2006) 279–302) by **$+0.00472$** (closing **$41.3\%$** of the refereed lower gap to the numerical estimate $p_c \approx 0.644700185$) and improves the best unrefereed lower bound $p_c \ge 0.636893$ (Couronné, `arXiv:2308.11259`, 2023) by **$+0.001107$** (closing **$14.2\%$** of the remaining lower gap). The upper endpoint $1$ is trivial (one-sided certified bound). The verifier uses **100% pure Python standard library** (zero third-party packages) and exact arbitrary-precision integer arithmetic.

---

## 1. Edge-Speed Criterion and $K$-Truncated Stochastic Domination

Consider two-dimensional oriented bond percolation on the diagonal square lattice $\{(x, t) \in \mathbb{Z}^2 : x + t \text{ even}\}$, with directed edges $(x, t) \to (x \pm 1, t + 1)$ independently open with probability $p \in [0, 1]$. Under the coordinate shift $i = (x + t)/2 \in \mathbb{Z}$, each site $i$ at time $t$ has two outgoing directed edges $i \to i$ and $i \to i + 1$ to time $t + 1$, independently open with probability $p$.

Let $\xi_t \subseteq \mathbb{Z}$ be the set of sites reachable from the half-line $\xi_0 = (-\infty, 0] \cap \mathbb{Z}$ by open directed paths of length $t$, and let $r_t = \max \xi_t$ be the rightmost occupied site in shifted coordinates (corresponding to $x_t = 2 r_t - t$ in symmetric coordinates). By **Durrett (1984)** (*Ann. Probab.* **12**, 999–1040, Section 3), the subadditive limit
$$\alpha_{\mathrm{sym}}(p) = \lim_{t \to \infty} \frac{\mathbb{E}[2 r_t - t]}{t} = 2 \lim_{t \to \infty} \frac{\mathbb{E}[r_t]}{t} - 1$$
exists and satisfies $\alpha_{\mathrm{sym}}(p) > 0$ for every $p > p_c$. Contrapositively, proving
$$\limsup_{t \to \infty} \frac{\mathbb{E}[r_t]}{t} < \frac{1}{2}$$
implies $\alpha_{\mathrm{sym}}(p) < 0$, hence **$p_c \ge p$**.

### $K$-Truncated Upper-Bounding Process

Fix an integer window $K \ge 1$ (here $K = 18$). Define the $K$-truncated process $(\tilde{\xi}_t)_{t \ge 0}$ coupled to $(\xi_t)_{t \ge 0}$ using the **same** bond realizations:
- Start with $\tilde{\xi}_0 = \xi_0 = (-\infty, 0] \cap \mathbb{Z}$.
- At each step $t \to t + 1$, evolve $\tilde{\xi}_t$ by one step of oriented bond percolation to obtain $\hat{\xi}_{t+1}$, let $\tilde{r}_{t+1} = \max \hat{\xi}_{t+1}$, and then **force all sites $\le \tilde{r}_{t+1} - (K + 1)$ to be occupied**:
  $$\tilde{\xi}_{t+1} = \hat{\xi}_{t+1} \cup \bigl(-\infty,\; \tilde{r}_{t+1} - (K + 1)\bigr].$$

**Lemma 1 (Monotonicity Coupling).** For every $t \ge 0$, $\xi_t \subseteq \tilde{\xi}_t$ almost surely, and consequently $r_t \le \tilde{r}_t$ almost surely.

*Proof.* Immediate by induction on $t$: the one-step oriented bond evolution is monotone with respect to inclusion, and adding occupied sites $\le \tilde{r}_{t+1} - (K + 1)$ only enlarges $\tilde{\xi}_{t+1}$. $\square$

Because $\tilde{r}_t \in \tilde{\xi}_t$ and every site $\le \tilde{r}_t - (K + 1)$ is occupied, the relative configuration $\tilde{\xi}_t - \tilde{r}_t$ is completely determined by the $K$-bit state $s_t \in \{0, 1\}^K$ recording the occupancy of sites $\tilde{r}_t - 1, \tilde{r}_t - 2, \dots, \tilde{r}_t - K$. Thus $(s_t)_{t \ge 0}$ is a finite-state Markov chain on $2^K$ states with one-step right-edge increment $\Delta r_t = \tilde{r}_{t+1} - \tilde{r}_t \in \{-(K+1), -K, \dots, 0, +1\}$.

---

## 2. Exact Supermartingale (Poisson Potential) Certificate

**Theorem (Finite-State Drift Bound).** Let $p \in (0, 1)$ be rational, and let $V : \{0, 1\}^K \to \mathbb{Q}$ be any finite rational potential function. Suppose there exists $\varepsilon > 0$ such that for **every** state $s \in \{0, 1\}^K$,
$$\mathbb{E}_p\bigl[\Delta r + V(s') - V(s) \mid s\bigr] \le \frac{1}{2} - \varepsilon.$$
Then $\limsup_{t \to \infty} \frac{\mathbb{E}[r_t]}{t} \le \frac{1}{2} - \varepsilon < \frac{1}{2}$, and therefore $p_c \ge p$.

*Proof.* Summing the one-step inequality from $t = 0$ to $T - 1$ and taking expectations gives
$$\mathbb{E}[\tilde{r}_T] + \mathbb{E}[V(s_T)] - V(s_0) \le T \left(\frac{1}{2} - \varepsilon\right).$$
Since $\{0, 1\}^K$ is finite, $V$ is bounded ($\min_s V(s) > -\infty$). Dividing by $T$, using Lemma 1 ($r_T \le \tilde{r}_T$), and letting $T \to \infty$ yields $\limsup_{T \to \infty} \frac{\mathbb{E}[r_T]}{T} \le \frac{1}{2} - \varepsilon < \frac{1}{2}$. By Durrett's edge-speed theorem, $p_c \ge p$. $\square$

---

## 3. $O(K \cdot 2^K)$ Exact Integer Adjoint Operator & Error Analysis

Given state $s \in \{0, 1\}^K$, the target sites at time $t + 1$ at offsets $m_j = 1 - j$ ($j = 0, 1, \dots, K + 1$) are conditionally **independent**, with occupancy probability $q_j(s) \in \{0,\; p,\; 2p - p^2\}$ depending only on the two parent bits $(s_{j-2}, s_{j-1})$ (with boundary parents $s_{-1} = 1$ at site $0$ and $s_K = 1$ at site $-(K+1)$).

This local dependency factorizes the forward push operator $\pi \mapsto \pi P_p$ into $K + 2$ elementary bit-by-bit linear maps of total complexity $O(K \cdot 2^K)$. Its exact transpose yields the backward (adjoint) operator
$$(T_p V)(s) = \mathbb{E}_p\bigl[\Delta r + V(s') \mid s\bigr]$$
in $O(K \cdot 2^K)$ operations without ever materializing the $2^K \times 2^K$ transition matrix.

### Zero Floating-Point Trust & Exact Integer Verification

In `run.py` at $K = 18$ ($N = 2^{18} = 262{,}144$ states) and $p = p_{\mathrm{num}} / p_{\mathrm{den}} = 319 / 500 = 0.638$:
1. **Brute-force operator self-check:** Before certifying $K = 18$, `run.py` verifies `adjoint_step_exact_int` at $K = 4$ against brute-force enumeration of all $2^{K+2} = 64$ target-column outcomes for all $16$ states in exact integer arithmetic (requiring exact equality $0$ difference).
2. **Untrusted candidate proposal:** Pure-Python floating-point coarse-to-fine prolongation ($K = 10 \to 12 \to 14 \to 16 \to 18$) proposes a candidate vector $V \in \mathbb{R}^{2^{18}}$. This vector is untrusted and quantized to integers $W_{\mathrm{int}}[s] = \mathrm{round}(V[s] \cdot V_{\mathrm{scale}})$ with $V_{\mathrm{scale}} = 10^9$.
3. **100% exact integer verification:** Setting $D = p_{\mathrm{den}}^2 = 500^2 = 250{,}000$, every single-site probability $q_j(s)$ and $1 - q_j(s)$ is an exact integer divided by $D$:
   $$P_1 = p_{\mathrm{num}} p_{\mathrm{den}},\quad Q_1 = (p_{\mathrm{den}} - p_{\mathrm{num}}) p_{\mathrm{den}},\quad P_2 = 2 p_{\mathrm{num}} p_{\mathrm{den}} - p_{\mathrm{num}}^2,\quad Q_2 = (p_{\mathrm{den}} - p_{\mathrm{num}})^2.$$
   Executing `adjoint_step_exact_int` strictly in arbitrary-precision Python `int` arithmetic produces the exact integer vector
   $$R[s] = D^{K + 2} \cdot V_{\mathrm{scale}} \cdot \mathbb{E}_p\bigl[\Delta r + \hat{V}(s') \mid s\bigr] \in \mathbb{Z}$$
   for all $262{,}144$ states ($\hat{V}(s) = W_{\mathrm{int}}[s] / V_{\mathrm{scale}}$). `run.py` then verifies the strict pure-integer inequality
   $$2 \bigl(R[s] - D^{K + 2} W_{\mathrm{int}}[s]\bigr) < D^{K + 2} V_{\mathrm{scale}} \qquad \forall s \in \{0, \dots, 2^{18} - 1\}.$$
   Since $\{0, 1\}^{18}$ is finite, this strict integer inequality implies $\max_s \mathbb{E}_p[\Delta r + \hat{V}(s') - \hat{V}(s) \mid s] \le \frac{1}{2} - \varepsilon$ with $\varepsilon \ge \frac{1}{2 D^{20} V_{\mathrm{scale}}} > 0$.

There are zero `assert` statements (all checks fail closed with `RuntimeError` under `python3 -O -I`) and **zero rounding or truncation error** in the certified bound $p_c \ge 319 / 500 = 0.638$.

---

## 4. Reproducibility

Run under isolated optimized Python (pure Python standard library, no third-party packages):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```
Expected stdout:
```json
{"interval": ["319/500", "1"]}
```

---

## 5. References

1. R. Durrett, *Oriented percolation in two dimensions*, Annals of Probability **12**(4) (1984), 999–1040.
2. V. Belitsky and T. L. Ritchie, *Improved lower bounds for the critical probability of oriented-bond percolation in two dimensions*, Journal of Statistical Physics **122** (2006), 279–302 (`arXiv:math/0412348`).
3. O. Couronné, *An update on lower bounds for the critical values of oriented percolation models*, `arXiv:2308.11259` (2023).

---

## Disclosure

This certificate, its Python verification program, and this documentation were developed with AI assistance. All mathematical and numerical claims are independently verified by the deterministic exact-integer program `run.py`.
