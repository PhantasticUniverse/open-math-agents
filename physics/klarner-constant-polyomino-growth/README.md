# Certified Enclosure for Klarner's Constant $\lambda$

## Claimed Certified Interval

$$\lambda \in [4.00253,\; 4.2485] \qquad (\text{width } 0.24597)$$

Here $A(n)$ is the number of fixed polyominoes (edge-connected $n$-cell subsets of $\mathbb{Z}^2$ modulo translation, with rotations and reflections distinguished; $A(1..8) = 1, 2, 6, 19, 63, 216, 760, 2725$), and $\lambda = \lim_{n\to\infty} A(n)^{1/n} = \sup_{n\ge 1} A(n)^{1/n}$ is Klarner's constant.

### Comparison with Prior Certified Bounds

| Source | Certified Lower Bound | Certified Upper Bound | Interval Width |
| :--- | :---: | :---: | :---: |
| Klarner & Rivest (1973) | — | `4.649551` | — |
| Barequet & Shalah (2022, `arXiv:1906.11447`) | — | `4.5252` | — |
| Bui (2025/2026, `arXiv:2511.00461`) | — | `4.5238` | — |
| Épi / Bake AI (Sep 2026) | — | `4.29569` | — |
| Left to Solve `PR #220874` | `4.00253` | `4.265` | `0.26247` |
| Left to Solve `PR #223564` | `3.947` | `4.255` | `0.308` |
| **This Certificate** | **`4.00253`** | **`4.2485`** | **`0.24597`** |

The certified upper bound $\lambda \le 4.2485$ breaks the $4.25$ barrier and improves upon all previously published and submitted upper bounds on Klarner's constant.

---

## Proof Overview

### 1. Lower Endpoint ($\lambda > 4.00253$)

Used as a refereed input per the problem specification: Barequet, Rote & Shalah (ESA 2015, LNCS 9294, 83–94; Commun. ACM 59(7) (2016) 88–95) proved $\lambda > 4.00253$ via twisted-cylinder transfer matrices of perimeter 27.

### 2. Certified Upper Endpoint ($\lambda \le 4.2485$)

For disjoint finite sets $S, F \subset \mathbb{Z}^2$ ($S \neq \emptyset$), let $C(S, F)$ be the family of finite sets $P \subset \mathbb{Z}^2$ containing $S$, avoiding $F$, and such that every edge-connected component of $P$ meets $S$. Write $H_{S,F}(z) = \sum_{P \in C(S,F)} z^{|P|}$ (with $H_{\emptyset, F}(z) = 1$). Every fixed polyomino translated so its bottom-leftmost cell is $(0,0)$ avoids the four anchor cells $(-1,0), (-1,-1), (0,-1), (1,-1)$, so $A(n) \le [z^n] H_0(z)$ for all $n \ge 1$, where state $0$ is $(\{(0,0)\}, \{(-1,0), (-1,-1), (0,-1), (1,-1)\})$.

1. **Lemma 1 (Exact Pivot Deletion & Closed-Mark Removal):** Choose a pivot $p \in S$ with undecided neighbors $U = N(p) \setminus (S \cup F)$. Branching over all $2^{|U|}$ occupied subsets $M \subseteq U$ gives $T_0 = (S \setminus \{p\}) \cup M$ and $D_0 = F \cup \{p\} \cup (U \setminus M)$. Every mark $q \in T_0$ whose four lattice neighbors already lie in $S \cup F \cup U = T_0 \cup D_0$ is closed and cannot connect to any outside site; deleting the set $C_{\mathrm{closed}}$ of all such closed marks gives a bijection onto $C(T, D)$ with $T = T_0 \setminus C_{\mathrm{closed}}$, $D = D_0 \cup C_{\mathrm{closed}}$, and exact weight factor $z^{1 + |C_{\mathrm{closed}}|}$.
2. **Lemma 2 (Symmetric Simultaneous-BFS Ownership Injection):** For any ordered partition $T = (G_1, \dots, G_k)$, assign each site $v \notin T$ adjacent to $T$ to the first group $G_j$ touching it (owned set $O_j$). Precoloring each $G_j$ and its occupied sites in $O_j$ by color $j$ and extending in simultaneous BFS rounds partitions any $Q \in C(T, D)$ into disjoint pieces $Q_j \in C(G_j, B_j)$ with
   $$B_j = \Bigl(D \cup (T \setminus G_j) \cup \bigcup_{h \neq j} O_h\Bigr) \setminus G_j,$$
   proving coefficientwise $H_{T,D}(z) \preceq \prod_{j=1}^k H_{G_j, B_j}(z)$. Our partitioner seeds each group from the mark maximizing proximity (count of other marks within $\ell_1$ distance $\le 2$, breaking ties by minimum total distance), grows compact groups of size $\le 5$ and $\ell_1$ diameter $\le 4$, and orders groups by descending size.
3. **Lemma 3 (Reachability Barrier Truncation & $D_4$ Isometry Relaxation):** Retaining only barriers in $B_j$ encountered within depth $d \le 8$ by a 2D bitmask BFS through unblocked cells produces a subset $F' \subseteq B_j$, and any $D_4$ isometry plus translation preserving $G_j$ and mapping $F'$ into $B_j$ yields $H_{G_j, B_j}(z) \preceq H_{S', F'}(z)$.
4. **Lemma 4 (Exact Arbitrary-Precision Python Integer Supersolution):** At $z = 1 / 4.2485 = 2000 / 8497$, `run.py` builds a closed system of **`818,061` states** and **`3,066,155` terms**, computes a candidate supersolution via degree-split vectorized fixed-point iteration with geometric extrapolation (`780` iterations, $y_0 \approx 1.613914$), converts it to nonnegative Python integers $Y_i$ with common denominator $L = 10^{13}$, polishes any 1-ULP rounding upward, and **verifies in 100% exact arbitrary-precision Python integer arithmetic** that every single state $i \in \{0, \dots, 818060\}$ satisfies
   $$q^{P_{\max}} L^{K_{\max} - 1} Y_i \;\ge\; \sum_{b} p^{\mathrm{pw}(b)} q^{P_{\max} - \mathrm{pw}(b)} L^{K_{\max} - |J(i,b)|} \prod_{j \in J(i,b)} Y_j.$$
   By induction on polynomial degree $N$, the partial sums $T_i(N) = \sum_{n=1}^N [z^n] H_i(z) z^n$ satisfy $T_i(N) \le Y_i / L$ for all $N$, hence $H_0(z) \le Y_0 / L < \infty$ and $\lambda \le 1/z = 4.2485$.
5. **Finite-Series Sanity Check:** `run.py` also builds a small 1,980-state instance of the exact same recurrence and verifies that its formal power-series coefficients `[1, 2, 6, 20, 71, 261, 984, 3778]` strictly dominate the known fixed polyomino counts $A(1..8) = [1, 2, 6, 19, 63, 216, 760, 2725]$.

---

## Reproduction & Verification

Run with Python 3 (`numpy` only, no external files or network):

```bash
python3 -O -I -B run.py
```

Observed performance on macOS (Apple Silicon):
- Wall-clock time: `141.32 s`
- Peak memory footprint: `450.7 MB` (`672 MB` max RSS)
- Final output line: `{"interval": ["4.00253", "4.2485"]}`

All checks are fail-closed (`RuntimeError`, zero `assert` statements).

---

## References

- D. A. Klarner & R. L. Rivest, *A procedure for improving the upper bound for the number of $n$-ominoes*, Canad. J. Math. **25** (1973), 585–602.
- G. Barequet, G. Rote & M. Shalah, *$\lambda > 4$: An improved lower bound on the growth constant of polyominoes*, ESA 2015 (LNCS 9294, 83–94) and Commun. ACM **59**(7) (2016), 88–95.
- G. Barequet & M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica **84** (2022), 3559–3586 (`arXiv:1906.11447`).
- V. Bui, *A convolutional approach to bounding the number of polyominoes*, `arXiv:2511.00461` (2025/2026).

*AI-assistance disclosure: This verification script, algorithmic optimization, and documentation were developed with AI assistance and independently verified end-to-end by deterministic execution, exact arbitrary-precision integer checking, and fault-injection testing.*
