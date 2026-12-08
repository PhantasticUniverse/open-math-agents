# Certified Upper Bound for Klarner's Constant (Square-Lattice Polyomino Growth Constant)

**Certified Interval:**
$$4 \le \lambda \le \frac{343}{80} \qquad \bigl(4.00 \le \lambda \le 4.2875\bigr)$$

This improves:
- the refereed upper bound $\lambda \le 4.5252$ (Barequet and Shalah 2022) by **$-0.2377$** (closing **$51.4\%$** of the remaining upper gap to the numerical estimate $\lambda \approx 4.06257$ of Jensen 2003);
- the unrefereed convolutional bound $\lambda \le 4.5238$ (Bui 2026, `arXiv:2511.00461v2`) by **$-0.2363$**;
- the unrefereed pattern-recurrence bound $\lambda \le 4.29569$ (Épi / Bake AI, September 2026, `BakeLab/Epi-results`) by **$-0.00819$**.

The lower endpoint $4$ is supported by the refereed twisted-cylinder transfer-matrix lower bound $\lambda > 4.00253$ of Barequet, Rote, and Shalah (2015, 2016).

---

## 1. Square Lattice Representation and $D_4$ Symmetry

Fixed polyominoes (site lattice animals on $\mathbb{Z}^2$) are finite edge-connected subsets of $\mathbb{Z}^2$ counted up to translation. Two cells $(x_1, y_1)$ and $(x_2, y_2)$ are adjacent iff $|x_1 - x_2| + |y_1 - y_2| = 1$, giving the 4-neighbor stencil $N(0,0) = \{(\pm 1, 0), (0, \pm 1)\}$.

The full symmetry group of $\mathbb{Z}^2$ fixing the origin is the 8-element dihedral group $D_4$ of $2 \times 2$ signed permutation matrices. `run.py` explicitly verifies that all $8$ matrices are distinct, unimodular ($|\det M| = 1$), preserve $N(0,0)$, and preserve the squared Euclidean norm $x^2 + y^2$. It also independently enumerates fixed polyominoes for $n = 1, \dots, 7$ directly from lattice adjacency and confirms exact agreement with OEIS A001168:
$$A(1 \dots 7) = [1, 2, 6, 19, 63, 216, 760].$$

---

## 2. Delayed-Split Adaptive Convolution Recurrence Theorem

For any finite nonempty connected set of occupied cells $O \subset \mathbb{Z}^2$ and any finite set of forbidden cells $F \subset \mathbb{Z}^2 \setminus O$, define the ordinary generating function of polyominoes containing $O$ and avoiding $F$, and its size-$N$ truncation:
$$G(O, F; x) = \sum_{\substack{P \text{ polyomino} \\ O \subseteq P,\; P \cap F = \emptyset}} x^{|P|}, \qquad G^{(N)}(O, F; x) = \sum_{\substack{P \text{ polyomino},\; |P| \le N \\ O \subseteq P,\; P \cap F = \emptyset}} x^{|P|}.$$

Three elementary structural properties hold:
1. **Translation and $D_4$ invariance:** $G^{(N)}(g(O) + t,\, g(F) + t;\, x) = G^{(N)}(O, F; x)$ for all $g \in D_4$ and $t \in \mathbb{Z}^2$.
2. **Monotonicity under forbidden-set clipping:** If $F' \subseteq F$, then $G^{(N)}(O, F; x) \le G^{(N)}(O, F'; x)$ term-by-term. In particular, clipping $F$ to $\{f \in F \setminus O : \min_{o \in O} \|f - o\|_2^2 \le 13\}$ yields a valid upper bound and defines canonical pattern states $[O, F]$ modulo $D_4 \ltimes \mathbb{Z}^2$.
3. **Root majorization:** Every fixed polyomino $P$ of size $n$ has a unique bottom-leftmost cell $c_0 = \min_{(y, x)} P$. Translating $c_0 \mapsto (0, 0)$ forbids all cells with $y < 0$ or $(y = 0,\, x < 0)$. Letting $F_0 = \{(x, y) : x^2 + y^2 \le 13,\; y < 0 \text{ or } (y = 0 \text{ and } x < 0)\}$, we have
   $$A(x) = \sum_{n \ge 1} A(n) x^n \preceq G(\{(0,0)\}, F_0; x).$$

For each canonical state $s = [O, F]$, `run.py` applies one of five mathematically valid reduction rules:
- **Rule `one` (closed singleton):** If $O = \{c\}$ and $N(c) \subseteq F$, then $P = \{c\}$ is the only valid polyomino, so $G^{(N)}(O, F; x) = x$.
- **Rule `del` (1 component — free peeling of a saturated non-cut cell):** If $c \in O$ has $N(c) \subseteq O \cup F$ and $O \setminus \{c\}$ is nonempty and connected, then for every valid $P \supseteq O$, $P' = P \setminus \{c\}$ is connected (every neighbor of $c$ in $P$ lies in the connected set $O \setminus \{c\}$), has size $|P| - 1$, contains $O \setminus \{c\}$, and avoids $F \cup \{c\}$. Injectivity of $P \mapsto P'$ gives
  $$G^{(N)}(O, F; x) \le x \cdot G^{(N-1)}(O \setminus \{c\},\, F \cup \{c\};\, x).$$
- **Rule `branch` (exact binary split on an undecided neighbor):** For any undecided neighbor $u \in N(O) \setminus (O \cup F)$, partitioning valid polyominoes by $u \notin P$ vs. $u \in P$ gives
  $$G^{(N)}(O, F; x) = G^{(N)}(O,\, F \cup \{u\};\, x) + G^{(N)}(O \cup \{u\},\, F;\, x).$$
  Automatically branching on cycle-closing cells (undecided cells adjacent to $\ge 2$ cells of $O$, up to $|O| \le 5$) and sensitivity-selected high-weight states (up to $|O| \le 8$) eliminates local 4-cycle and 6-cycle overcounting by turning cut vertices into non-cut vertices that peel for free.
- **Rule `del` ($m \in \{2, 3\}$ components — saturated cut-vertex BFS Voronoi split):** If $c \in O$ has $N(c) \subseteq O \cup F$ and $O \setminus \{c\}$ splits into connected components $C_{r_0}, \dots, C_{r_{m-1}}$, run simultaneous multi-source BFS in $P' = P \setminus \{c\}$ from seeds $C_{r_0}, \dots, C_{r_{m-1}}$ with tie-breaking in favor of the smallest index `pos`. Because every neighbor of $c$ in $P$ lies in $O \setminus \{c\}$, $P'$ is partitioned into $m$ disjoint connected polyominoes $P_{r_0}, \dots, P_{r_{m-1}}$ with $C_{r_j} \subseteq P_{r_j}$ and $\sum_j |P_{r_j}| = |P| - 1$ (so each $|P_{r_j}| \le N - 1$). Each $P_{r_{\mathrm{pos}}}$ avoids
  $$F_{r_{\mathrm{pos}}} = F \cup \{c\} \cup \bigcup_{j \ne \mathrm{pos}} C_{r_j} \cup \bigcup_{p < \mathrm{pos}} \bigl(N(C_{r_p}) \setminus O\bigr) \cup \bigcup_{nx > \mathrm{pos}} \Bigl(N(C_{r_{nx}}) \setminus \bigl(O \cup \bigcup_{t \le \mathrm{pos}} N(C_{r_t})\bigr)\Bigr),$$
  since every cell at distance 1 from an earlier seed $p < \mathrm{pos}$ is captured at BFS level 1 by a seed $\le p$, and every cell at distance 1 from a later seed $nx > \mathrm{pos}$ that is not adjacent to any seed $\le \mathrm{pos}$ has distance 1 to $C_{r_{nx}}$ and distance $\ge 2$ to $C_{r_{\mathrm{pos}}}$. Injectivity of $P \mapsto (P_{r_0}, \dots, P_{r_{m-1}})$ yields
  $$G^{(N)}(O, F; x) \le x \prod_{j=0}^{m-1} G^{(N-1)}(C_{r_j},\, F_{r_j};\, x).$$
- **Rule `split` (connected bipartition BFS Voronoi split):** For any partition $O = C_1 \sqcup C_2$ into two nonempty connected sets, simultaneous 2-source BFS in $P$ from $C_1$ (priority 1) and $C_2$ (priority 2) partitions $P = P_1 \sqcup P_2$ into two nonempty connected polyominoes with $|P_1| + |P_2| = |P|$ (so $|P_1|, |P_2| \le N - 1$), avoiding $F_1 = F \cup C_2 \cup (N(C_2) \setminus (C_1 \cup N(C_1)))$ and $F_2 = F \cup C_1 \cup (N(C_1) \setminus C_2)$ respectively. Injectivity of $P \mapsto (P_1, P_2)$ yields
  $$G^{(N)}(O, F; x) \le G^{(N-1)}(C_1, F_1; x) \cdot G^{(N-1)}(C_2, F_2; x).$$

---

## 3. Well-Foundedness, Monotone Supersolution Criterion, and Exact Integer Verification

**Lemma (Well-Founded Monotone Supersolution Bound).** Let $R$ be the number of reachable states from the root state $0 = [\{(0,0)\}, F_0]$. Suppose:
1. The directed subgraph of zero-size-drop (`branch`) edges on $\{0, \dots, R-1\}$ is acyclic (verified explicitly in `run.py` by Kahn's topological sort, yielding a bottom-up ordering $\mathrm{topo}$).
2. At a positive rational $x = x_{\mathrm{num}} / x_{\mathrm{den}} \in \mathbb{Q}_{>0}$, there exists a strictly positive rational vector $y = (y_0, \dots, y_{R-1}) \in \mathbb{Q}_{>0}^R$ satisfying the recurrence inequality for every state $s \in \{0, \dots, R-1\}$.

Then $G^{(N)}_s(x) \le y_s$ for all $N \ge 1$ and all $s$, so $A(x) \le G_0(x) \le y_0 < \infty$, and hence $\lambda = \lim_{n \to \infty} A(n)^{1/n} \le 1/x$.

*Proof.* We induct lexicographically on $(N, \mathrm{rank}(s))$, where $N \ge 1$ is the polyomino size truncation and $\mathrm{rank}(s)$ is the position of $s$ in the bottom-up topological order of `branch` edges. Every `one`, `del`, and `split` rule evaluates children only at size $\le N - 1$ (with $G^{(0)} = 0$), while every `branch` rule evaluates children at size $N$ with strictly smaller $\mathrm{rank}$. By non-negativity of all terms and the supersolution inequalities, $G^{(N)}_s(x) \le y_s$ holds for all $N \ge 1$ and all $s$. In particular, $A(n) x^n \le G_0^{(n)}(x) \le y_0$ for every $n \ge 1$; taking $n$-th roots and letting $n \to \infty$ gives $\lambda \le 1/x$. $\square$

### Exact Integer Arithmetic & Error Analysis

Floating-point fixed-point iteration and adjoint sensitivity computation in `run.py` are **untrusted**: sensitivity is used only to select which valid rules to apply, and floating-point iteration at $x_{\mathrm{prop}} = (1 + 10^{-5}) x$ is used only to propose a candidate vector. That candidate is quantized to strictly positive integers $Y_s = \lceil y_s S \rceil$ with $S = 10^{12}$ (representing exact rationals $\hat{y}_s = Y_s / S \in \mathbb{Q}_{>0}$), polished along $\mathrm{topo}$ in exact integer arithmetic, and then **independently verified** at $x = 80/343$ ($\lambda \le 343/80 = 4.2875$) by checking the cleared-denominator arbitrary-precision Python integer inequalities for all $R$ reachable states:
- `one`: $x_{\mathrm{num}} S \le x_{\mathrm{den}} Y_s$,
- `del` (1 child $a$): $x_{\mathrm{num}} Y_a \le x_{\mathrm{den}} Y_s$,
- `del` (2 children $a, b$): $x_{\mathrm{num}} Y_a Y_b \le x_{\mathrm{den}} S Y_s$,
- `del` (3 children $a, b, c$): $x_{\mathrm{num}} Y_a Y_b Y_c \le x_{\mathrm{den}} S^2 Y_s$,
- `branch` ($a, b$): $Y_a + Y_b \le Y_s$,
- `split` ($a, b$): $Y_a Y_b \le S Y_s$.

`run.py` additionally computes the exact integer low-order series coefficients $[x^n] Y_0(x)$ for $n = 1, \dots, 7$ and verifies $[x^n] Y_0(x) \ge A(n)$ term-by-term. There are zero floating-point operations in the certification step and zero `assert` statements (all checks fail closed with `RuntimeError` under `python3 -O -I`). Consequently, there is **zero rounding or truncation error** in the certified upper bound $\lambda \le 343/80 = 4.2875$.

---

## 4. Reproducibility

Run under isolated optimized Python (pure Python standard library, no third-party packages):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```
Expected stdout:
```json
{"interval": ["4", "343/80"]}
```

---

## 5. References

1. D. A. Klarner, *Cell growth problems*, Canadian Journal of Mathematics **19** (1967), 851–863.
2. D. A. Klarner and R. L. Rivest, *A procedure for improving the upper bound for the number of $n$-ominoes*, Canadian Journal of Mathematics **25**(3) (1973), 585–602.
3. N. Madras, *A pattern theorem for lattice clusters*, Annals of Combinatorics **3** (1999), 357–384.
4. I. Jensen, *Counting polyominoes: A parallel implementation for cluster computing*, ICCS 2003, LNCS **2659** (2003), 203–212.
5. G. Barequet, G. Rote, and M. Shalah, *$\lambda > 4$: An improved lower bound on the growth constant of polyominoes*, ESA 2015, LNCS **9294**, 83–94 (`doi:10.1007/978-3-662-48350-3_8`); and Communications of the ACM **59**(7) (2016), 88–95 (`doi:10.1145/2851485`).
6. G. Barequet and M. Shalah, *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica **84** (2022), 3559–3586 (`arXiv:1906.11447`).
7. V. Bui, *A convolutional approach to bounding the number of polyominoes*, `arXiv:2511.00461v2` (6 May 2026).
8. OEIS Foundation Inc., *Sequence A001168: Number of fixed polyominoes with $n$ cells*, https://oeis.org/A001168.

---

## Disclosure

This certificate, its Python verification program, and this documentation were developed with AI assistance. All mathematical claims are independently verified by the deterministic exact-integer program `run.py`.
