# Certified Enclosure for the Growth Constant of Polyiamonds ($\lambda_T$)

**Certified interval:**

$$\frac{7427}{2500} \le \lambda_T \le \frac{16117}{5000} \qquad (2.9708 \le \lambda_T \le 3.2234)$$

This enclosure has width $0.2526$, narrowing the published interval $[2.8578, 3.6107186\ldots]$ (Bui 2023; Barequet--Rote--Shalah 2019; Bui 2025) by a factor of $2.98\times$ and improving both endpoints simultaneously:

- **Lower bound:** $+0.1130$ above Bui (2023) ($2.8578$).
- **Upper bound:** $-0.3873$ below Bui (2025) ($3.6107186\ldots$) and Barequet--Rote--Shalah (2019) ($3.6108$).

## 1. Lower Bound ($\lambda_T \ge 7427/2500 = 2.9708$)

### Covering-map lift from the honeycomb twisted cylinder
Represent the honeycomb lattice $\mathbb{H}$ in brickwall coordinates $(c, r) \in \mathbb{Z}^2$ with vertical edges $(c, r) \sim (c, r+1)$ and horizontal edges $(c, r) \sim (c+1, r)$ whenever $c + r$ is even. For any odd integer $W \ge 3$, the shift $(1, W)$ preserves $(c + r) \bmod 2$ and is therefore a Bravais lattice translation of $\mathbb{H}$. The quotient $\mathcal{H}_W = \mathbb{H} / \langle (1, W) \rangle$ is the honeycomb twisted cylinder of width $W$. Under the covering map $\pi(c, r) = r - Wc \in \mathbb{Z}$, vertices of $\mathcal{H}_W$ are indexed by $k \in \mathbb{Z}$ with edges $k \sim k+1$ (all $k$) and $k \sim k - W$ (even $k$).

By the spanning-tree covering-map lift (Barequet--Moffie--Ribó--Rote 2006, Lemma 1), every fixed $n$-polyiamond $Y \subset \mathcal{H}_W$ (counted up to even shifts $k \mapsto k+2$, which correspond to Bravais translations of $\mathbb{H}$) lifts injectively via any spanning tree $T$ of $G(Y)$ to a planar $n$-polyiamond $\beta(Y) \subset \mathbb{H}$ satisfying $\pi(\beta(Y)) = Y$. Hence $Z_W(n) \le T(n)$ for every $n \ge 1$, and $\lambda_W \le \lambda_T$.

### Compressed 2-step transfer matrix and exact Collatz--Wielandt certificate
Before deciding an even site $k$, every even site in $\{k-W, \dots, k-2\}$ has already had all three of its neighbors decided, leaving only the $m = (W+1)/2$ odd sites $\{k-W, k-W+2, \dots, k-1\}$ in the active frontier. Composing two consecutive site decisions (even $k$ followed by odd $k+1$) yields a 2-step transfer operator $M(x) = T_{00} + x(T_{01} + T_{10}) + x^2 T_{11}$ on non-crossing connectivity partitions of length $m$. For $W = 25$ ($m = 13$), the reachable non-empty state space $S$ starting from the single-occupied state $s_0 = (0, \dots, 0, 1)$ has $|S| = 5{,}351{,}932$ states.

In `run.py`, an untrusted float64 power iteration generates a candidate vector, which is quantized to strictly positive integers $v \in \mathbb{Z}_{>0}^{|S|}$ and checked in bit-exact 2-limb base-$2^{26}$ integer arithmetic (with an explicit overflow assertion) to satisfy

$$P_L^2 (T_{00} v) + P_L Q_L (T_{01} v + T_{10} v) + Q_L^2 (T_{11} v) \ge P_L^2 v$$

at $P_L / Q_L = 7427 / 2500$ ($x = Q_L / P_L$). Inductively $M(x)^k v \ge v$ for all $k \ge 1$. Appending a closing block of $W$ occupied sites to any length-$k$ path from $s_0$ merges all frontier components into a single connected polyiamond on $\mathcal{H}_W$ of unique span $2k + W$, so $\sum_{n \ge 1} Z_{25}(n) x^n \ge x^W \sum_{k \ge 1} v_{s_0} / \max_j v_j = +\infty$, proving $\lambda_T \ge \lambda_{25} \ge 7427/2500$.

## 2. Upper Bound ($\lambda_T \le 16117/5000 = 3.2234$)

### Convolutional multi-cell recurrence system
Using symmetric honeycomb coordinates $(a, b, c) \in \mathbb{Z}^3$ with $a + b + c \in \{0, 1\}$ (where $D_3$ permutations of coordinates and sublattice inversion $p \mapsto v - p$ generate all lattice automorphisms), each state $i \in \{0, \dots, 987\}$ represents a canonical pattern $(O_i, F_i)$ of required connected occupied cells $O_i$ and forbidden cells $F_i$. Letting $\Phi_i(x) = \sum_{n \ge 1} f_i(n) x^n$ be its generating function, every $n$-polyiamond $P$ has a unique vertex minimizing $L(a, b, c) = (b - c, 2a - b - c)$, yielding $T(n) \le f_0(n) + f_1(n)$ for the two half-plane root patterns $0, 1$.

Each state $i$ is bounded by one of five exact combinatorial rules (extending Bui 2025, arXiv:2510.06806 and arXiv:2511.00461):
- **Dead:** $N(O) \subseteq O \cup F \implies \Phi_i(x) \le x^{|O|}$.
- **Peel:** $c \in O$ with $N(c) \subseteq O \cup F$ and $O \setminus \{c\}$ connected $\implies \Phi_i(x) \le x \Phi_j(x)$ where $(O_j, F_j)$ relaxes $(O \setminus \{c\}, F \cup \{c\})$.
- **Split:** $u \in N(O) \setminus (O \cup F) \implies \Phi_i(x) \le \Phi_{j_1}(x) + \Phi_{j_2}(x)$ for $(O, F \cup \{u\})$ and $(O \cup \{u\}, F)$.
- **Cut (cut-vertex `cut5b`):** $c \in O$ with $N(c) \subseteq O \cup F$ and $O \setminus \{c\} = O_1 \sqcup O_2$ (non-adjacent connected components) $\implies \Phi_i(x) \le x \Phi_{j_1}(x) \Phi_{j_2}(x)$ by partitioning $P \setminus \{c\}$ via a spanning-tree cut allocating $N(O_1) \setminus N(O_2)$ to $P_1$, $N(O_2) \setminus N(O_1)$ to $P_2$, and shared neighbors to one side.
- **Cut (bipartition `cut5a`):** $O = O_1 \sqcup O_2$ (connected) $\implies \Phi_i(x) \le \Phi_{j_1}(x) \Phi_{j_2}(x)$ with the same neighbor allocation, where every convolution term has $i, j \ge 1$ (hence $i, j \le n - 1$).

### Zero-trust verification
`run.py` independently verifies from first principles: (i) half-plane relaxation for roots $0$ and $1$; (ii) connectivity and coordinate validity of all 988 patterns; (iii) every combinatorial rule witness against the honeycomb lattice; (iv) acyclicity of the `split` subgraph via Kahn topological sort (establishing strong induction on $(n, \text{topo\_rank})$); and (v) all 988 supersolution inequalities $V_i \ge \text{RHS}_i(V, Q_U/P_U)$ in exact Python `int` arithmetic at $P_U/Q_U = 16117/5000$ ($D = 10^{12}$).

## Reproducibility

```bash
python3 -I run.py
```

Outputs `{"interval": ["7427/2500", "16117/5000"]}` in ~80 seconds using Python 3 and NumPy (`< 1 GB` peak RSS).
