# Certified Enclosure for the 2D Oriented Bond Percolation Critical Probability

This submission certifies the rigorous enclosure

$$p_c \in \left[\frac{6389}{10000},\; \frac{2}{3}\right] = [0.6389,\; 0.666666\ldots]$$

for the critical probability $p_c$ of two-dimensional oriented bond percolation on the square lattice (numerical estimate $p_c \approx 0.644700185$).

- **Lower bound ($p_c \ge 6389/10000 = 0.6389$):** Strictly improves the best previously published rigorous lower bound $0.636893$ (Couronné 2023) by $+0.002007$, certified on a $2^{21} = 2{,}097{,}152$-state dominating right-edge Markov chain via a matrix-free convex-combination butterfly with rigorous IEEE-754 uniform error bounds.
- **Upper bound ($p_c \le 2/3$):** Proved by T. M. Liggett, *Survival of discrete time growth models, with applications to oriented percolation*, Ann. Appl. Probab. 5(3) (1995), 613–636, Theorem 1.1.

---

## 1. Finite Criterion for the Lower Bound ($p_c \ge 0.6389$)

### 1.1 Dominating Right-Edge Markov Chain (Durrett 1984; Belitsky & Ritchie 2006)
Consider two-dimensional oriented bond percolation on $\{(x, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 0} : x + n \text{ even}\}$, where each vertex $(x, n)$ has two outgoing bonds to $(x - 1, n + 1)$ and $(x + 1, n + 1)$, independently open with probability $p$. Starting from the half-line $\xi_0 = \{0, -2, -4, \dots\}$, let $r_n = \max \xi_n$ be the rightmost wet site at time $n$. By Durrett (1984, *Ann. Probab.* 12(4):999–1040, Section 3), the asymptotic edge speed $\alpha(p) = \lim_{n \to \infty} \mathbb{E}_p[r_n]/n$ satisfies $p_c = \inf\{p : \alpha(p) > 0\}$; in particular, $\alpha(p) < 0 \implies p_c \ge p$.

Fix $k = 21$ and define the $k$-bit dominating process $\tilde{\xi}_n$: after shifting the origin to the current rightmost wet site $\tilde{r}_n$ (so site $0$ is always wet), we track the occupancy of the $k$ sites $-2, -4, \dots, -2k$ by a state $s \in \{0, 1\}^k$, and force all sites $\le -2(k+1)$ to be wet (`1`). At step $n + 1$, the $k + 2$ candidate sites $y_0, \dots, y_{k+1}$ (at relative positions $+1, -1, \dots, 1 - 2(k+1)$) are conditionally independent given $s$, with open probabilities:
- $y_0$: $q_1 = p$ (parent $x_0 = 1$);
- $y_j$ ($1 \le j \le k$): $0$, $q_1 = p$, or $q_2 = 2p - p^2$ according as $x_{j-1} + x_j \in \{0, 1, 2\}$;
- $y_{k+1}$: $q_1$ or $q_2$ according as $x_k \in \{0, 1\}$ (since $x_{k+1} = 1$ is forced).

All sites $y_m$ for $m \ge k + 2$ are forced wet (`1`). Letting $j^* = \min\{j \ge 0 : y_j = 1\} \in \{0, \dots, k+2\}$, the new rightmost wet site shifts by $\Delta(Y) = 1 - 2j^*$ and the new $k$-bit state $s'(Y)$ consists of $(y_{j^*+1}, \dots, y_{j^*+k})$. Because oriented bond percolation is attractive (monotone), forcing extra sites wet only increases the wet set, so $\tilde{r}_n \ge r_n$ identically and $\tilde{\alpha}_k(p) \ge \alpha(p)$.

### 1.2 Lyapunov / Poisson Drift Criterion
If there exists a bounded function $H : \{0, 1\}^k \to \mathbb{R}$ and $\varepsilon > 0$ such that
$$(P_p H + \Delta)(s) - H(s) = \mathbb{E}_p\big[H(s') + \Delta \mid s\big] - H(s) \le -\varepsilon < 0 \qquad \forall s \in \{0, 1\}^k,$$
then by telescoping expectations over $n$ steps,
$$\mathbb{E}_p[\tilde{r}_n] \le -n\varepsilon + \max H - \min H \implies \alpha(p) \le \tilde{\alpha}_k(p) \le -\varepsilon < 0 \implies p_c \ge p.$$

### 1.3 Matrix-Free Convex-Combination Butterfly & Rigorous Error Analysis
Because $y_0, \dots, y_{k+1}$ are conditionally independent given $s$ and each $y_j$ depends only on $(x_{j-1}, x_j)$, `run.py` evaluates $(P_p H + \Delta)(s)$ for all $2^{21} = 2{,}097{,}152$ states in $O(k \cdot 2^k)$ operations via a $(k+2)$-stage butterfly (marginalizing $y_j$ while introducing $x_j$ one bit at a time).

After finding a candidate potential $h$ by multigrid warm-started relative value iteration ($k = 14 \to 16 \to 18 \to 20 \to 21$), `run.py` rounds $h$ to exact dyadic IEEE-754 doubles $H_{\mathrm{ex}}$ (multiples of $2^{-20}$, zero representation error) and executes a single certification pass of the butterfly. Every stage applies either the identity or a convex combination $(1 - q)a + q b$ ($q \in \{q_1, q_2\} \subset [0, 1]$). Because $(1 - q) + q = 1$, entrywise errors propagate with exact amplification factor $1$ per stage:
$$\varepsilon_{t+1} \le \varepsilon_t + (2\delta_p + 3u) M_t, \qquad M_{t+1} \le M_t (1 + 2\delta_p + 3u),$$
where $u = 2^{-53}$ and $\delta_p$ bounds the float64 representation error of $\{q_1, 1 - q_1, q_2, 1 - q_2\}$ computed in 50-digit outward-rounded `mpmath.iv` arithmetic. Adding the final subtraction rounding bound $u(M_{k+2} + \max |H_{\mathrm{ex}}|)$ yields a rigorous upper bound $\varepsilon_{\mathrm{total}} < 10^{-11}$. `run.py` asserts $\max_s (\mathrm{fl}((P_p H_{\mathrm{ex}} + \Delta)(s) - H_{\mathrm{ex}}(s))) + \varepsilon_{\mathrm{total}} < 0$, certifying $p_c \ge 6389/10000$ across all $2^{21}$ states.

---

## 2. Reproducibility & Provenance
- Run `python3 -I run.py` (Python 3.12 with `numpy` and `mpmath`, no network; completes in ~25 seconds on 1 CPU core, < 250 MB RAM).
- Assisted by Antigravity / Gemini for butterfly algorithm design and certification scripting; all $2^{21}$ drift inequalities are verified from scratch by `run.py`.
