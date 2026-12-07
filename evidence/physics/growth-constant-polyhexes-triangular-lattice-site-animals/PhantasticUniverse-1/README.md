# Certified Growth-Constant Enclosure for Fixed Polyhexes (Triangular-Lattice Site Animals)

This submission rigorously certifies the growth constant $\lambda_H = \lim_{n \to \infty} H(n)^{1/n}$ of fixed polyhexes (site animals on the triangular lattice, OEIS A001207):

$$\frac{2513}{500} \le \lambda_H \le \frac{27933}{5000} \qquad \text{(i.e., } 5.026 \le \lambda_H \le 5.5866,\; \text{width } 0.5606\text{)}.$$

Both bounds are verified from first principles in **100% exact integer arithmetic** (zero floating-point trust).

---

## 1. Lower Bound ($\lambda_H \ge 2513/500 = 5.026$)

- **Twisted Cylinder $T_{18}$:** On the triangular-lattice twisted cylinder $T_W$ ($W = 18$), site $t \in \mathbb{Z}$ connects to $t - 1$, $t - (W - 1)$, and $t - W$. Because adjacent occupied frontier sites always belong to the same connected component, the exact planar non-crossing frontier automaton has $18{,}199{,}283$ states (`3`-bit-per-slot bracket codes).
- **Transition Cross-Check:** `run.py` first cross-checks the vectorized bracket transition builder entry-for-entry against a brute-force Union-Find partition builder at $W = 6$.
- **Exact `uint64` Collatz–Wielandt Verification:** After untrusted `float32` power iteration yields a positive candidate vector $v > 0$ (quantized to `uint32` in $[1, 2^{30}]$), `run.py` verifies
  $$Q_L v[o_{\text{dst}}(s)] + P_L v[e_{\text{dst}}(s)] \ge P_L v[s] \qquad (P_L = 2513,\; Q_L = 500)$$
  for all $18{,}199{,}283$ states in bit-exact overflow-free `uint64` arithmetic ($P_L \cdot 2^{30} < 2.7 \times 10^{12} \ll 2^{64}$).
- **Closure & Spanning-Tree Lift:** Appending one full row of $W = 18$ occupied sites closes any frontier state into a single connected animal on $T_{18}$, so divergence of $\sum_k (M_{18}(Q_L/P_L)^k v)_{s_0}$ implies $\sum_{n \ge 1} Z_{18}(n) (Q_L/P_L)^n = +\infty$. By the spanning-tree covering-map lift (Barequet–Moffie–Ribó–Rote 2006, Lemma 1), $Z_{18}(n) \le H(n)$ for all $n \ge 1$, hence $\lambda_H \ge \lambda_{18} \ge 2513/500$.

---

## 2. Upper Bound ($\lambda_H \le 27933/5000 = 5.5866$)

- Reconstructs from scratch a closed system of $28{,}595$ nonnegative polynomial inequalities on $D_6$-canonical local forbidden-cell patterns (adaptive Euclidean shells up to $r^2 \le 16$, 60-cell window) using two-sided pair-collision branching (zero minus signs).
- Decodes the embedded integer supersolution $C_i \in \mathbb{Z}_{>0}$ and verifies $\Phi_i(5000/27933; C/2^{22}) \le C_i/2^{22}$ for all $28{,}595$ states in exact arbitrary-precision Python `int` arithmetic.

---

## Execution

```bash
python3 -I run.py
```

Prints `{"interval": ["2513/500", "27933/5000"]}` using only Python's standard library and `numpy`.
