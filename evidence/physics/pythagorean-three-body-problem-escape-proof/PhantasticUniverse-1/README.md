# Rigorous Escape and Global Non-Collision Proof for Burrau's Pythagorean Three-Body Problem

## Claim

`claim.json` certifies $\chi \in [1, 1]$, proving that the solution of Burrau's Pythagorean three-body problem ($m_1 = 3, m_2 = 4, m_3 = 5$, initial positions $q_1(0) = (1, 3)$, $q_2(0) = (-2, -1)$, $q_3(0) = (1, -1)$, zero initial velocities, $G = 1$):

1. is **collision-free for all $t \ge 0$**,
2. satisfies $|q_1(t) - (4q_2(t) + 5q_3(t))/9| \to \infty$ as $t \to \infty$ (permanent escape of $m_1$), and
3. keeps $|q_2(t) - q_3(t)|$ bounded for all $t \ge 0$ (permanent binary of $m_2, m_3$).

## 1. Exact Reduction to 8D Jacobi Coordinates

At $t = 0$, the centre of mass is $m_1 q_1(0) + m_2 q_2(0) + m_3 q_3(0) = (0, 0)$ and total momentum is $(0, 0)$. By Newton's third law, both vanish identically on the maximal interval of existence. Define the Jacobi coordinates:
$$r = q_3 - q_2, \qquad R = q_1 - \frac{4q_2 + 5q_3}{9} = \frac{4}{3} q_1,$$
with inverse $q_1 = \frac{3}{4} R$, $q_2 = -\frac{1}{4} R - \frac{5}{9} r$, $q_3 = -\frac{1}{4} R + \frac{4}{9} r$. Let $M_{23} = m_2 + m_3 = 9$, $M = 12$, $\mu_{23} = \frac{m_2 m_3}{M_{23}} = \frac{20}{9}$, and $\mu_1 = \frac{m_1 M_{23}}{M} = \frac{9}{4}$. The pairwise displacement vectors are
$$d_0 = q_3 - q_2 = r, \qquad d_1 = q_2 - q_1 = -R - \frac{5}{9} r, \qquad d_2 = q_3 - q_1 = -R + \frac{4}{9} r,$$
and the exact equations of motion for $x = (r_x, r_y, R_x, R_y, \dot r_x, \dot r_y, \dot R_x, \dot R_y) \in \mathbb{R}^8$ are
$$\ddot r = -9 \frac{d_0}{|d_0|^3} + 3 \left(\frac{d_1}{|d_1|^3} - \frac{d_2}{|d_2|^3}\right), \qquad \ddot R = \frac{16}{3}\frac{d_1}{|d_1|^3} + \frac{20}{3}\frac{d_2}{|d_2|^3},$$
with exact initial state $r(0) = (3, 0)$, $R(0) = (4/3, 4)$, $\dot r(0) = \dot R(0) = (0, 0)$ and conserved total energy
$$E = \frac{1}{2}\mu_{23}|\dot r|^2 + \frac{1}{2}\mu_1|\dot R|^2 - \frac{20}{|d_0|} - \frac{12}{|d_1|} - \frac{15}{|d_2|} = -\frac{769}{60}.$$
In `run.py`, the non-dyadic initial coordinate $R_x(0) = 4/3$ is rigorously enclosed in 256-bit `mpmath.libmp` interval arithmetic (`mpi_div`).

## 2. Validated Integration on $[0, T]$ ($T \approx 61.4626$)

At each step $t_k \to t_{k+1} = t_k + h$ (with exact dyadic $h > 0$), the true solution is enclosed in a Lohner parallelotope representation
$$x(t_k) \in \hat x_k + B_k [-r_k, r_k],$$
where $\hat x_k \in \mathbb{R}^8$ is an exact 256-bit dyadic point, $B_k \in \mathbb{R}^{8\times 8}$ is an exact `float64` invertible matrix, and $r_k \in \mathbb{R}_{\ge 0}^8$.

1. **Taylor A Priori Enclosure & Collision-Freeness on $[t_k, t_{k+1}]$.**
   Working in scaled time $s = (t - t_k)/h \in [0, 1]$ (eliminating floating-point overflow/underflow during close approaches such as $r_{23} \approx 4.14 \times 10^{-4}$ near $t \approx 15.83$), `jacobi_taylor_scaled_f64` computes the scaled Taylor coefficients $\tilde c_k = c_k h^k$ up to degree $N = 28$ using exact IEEE-754 outward-rounded (`math.nextafter`) `float64` intervals. For a candidate box $Y_k \subset \mathbb{R}^8$, `jacobi_taylor_scaled_f64(Y_k, N + 1, h)` verifies $|d_p(Y_k)|^2 > 0$ for $p \in \{0, 1, 2\}$ (proving real-analyticity and zero collisions on $Y_k$) and verifies the strict inclusion
   $$P_N([0, h]; X_k) + E_{\mathrm{rem}}(Y_k) \subsetneq Y_k,$$
   where $E_{\mathrm{rem},q} = [0, 1] \cdot \tilde c_{N+1}(Y_k)$ and $E_{\mathrm{rem},v} = [0, 1] \cdot \frac{N+1}{h}\tilde c_{N+1}(Y_k)$. By Taylor's theorem with Lagrange remainder and a standard continuity argument, every solution starting in $X_k$ exists on $[t_k, t_{k+1}]$, stays strictly inside $Y_k$ (hence is collision-free), and satisfies $\Phi_h(x) \in P_N(h; x) + E_{\mathrm{rem}}(Y_k)$.

2. **High-Precision Center Evaluation.**
   $P_N(h; \hat x_k)$ is evaluated in 256-bit `mpmath.libmp` interval arithmetic (`mpi_*`), producing the next dyadic center $\hat x_{k+1}$ and a rigorous upper bound on the centre roundoff plus Lagrange remainder $\delta_{\mathrm{tot}}$.

3. **Mean-Value Propagation & Lohner Parallelotope/QR.**
   Applying the Mean Value Theorem directly to the truncated Taylor polynomial $x \mapsto P_N(h; x)$ on $X_k$ gives
   $$\Phi_h(x) - \hat x_{k+1} \in [D_x P_N(h; X_k)]\, B_k [-r_k, r_k] + [-\delta_{\mathrm{tot}}, \delta_{\mathrm{tot}}],$$
   requiring no separate variational remainder bound. The exact tangent matrix $[D_x P_N(h; X_k)]$ is enclosed by forward-mode automatic differentiation in midpoint-radius arithmetic using Higham's order-independent IEEE-754 dot-product error bound ($\gamma_n = nu/(1-nu) < 2^{-48}$ for $n \le 29$, guarded with `GAMMA = 2**-44`, `R_UP = 1 + 2**-44`, `TINY = 2**-960`). To prevent wrapping across close approaches, $B_{k+1}$ tracks the column-normalized midpoint of $[D_x P_N] B_k$ and switches to column-pivoted QR when $\kappa(B_{\mathrm{cand}}) > 5 \times 10^3$. Every matrix inversion $B_{k+1}^{-1}$ is rigorously enclosed via the Neumann series $B^{-1} = (I - E)^{-1} R$ with $E = I - RB$ computed in outward-rounded `float64` interval arithmetic (`||E||_inf < 0.5`).

On $[0, 61.462609]$, the run completes in 15,700 steps (0 retries), certifying
$$r_{23}(t) \ge 4.10 \times 10^{-4}, \quad r_{12}(t) \ge 0.469, \quad r_{13}(t) \ge 0.0707,$$
with final enclosure radius $\le 5.49 \times 10^{-12}$ and verifying $-769/60 \in E(X(T))$.

## 3. Self-Contained Permanent Escape and Global Non-Collision Theorem for $t \ge T$

Fix $r_* = 8/5 = 1.6$, $c = \frac{5}{9} r_* = \frac{8}{9}$, and suppose at time $T$ our 256-bit interval enclosure verifies:
1. $|r(T)| < r_*$, $w_0 := R_0 - c > 0$ (where $R_0 \le |R(T)|$), and $v_0 > 0$ (where $v_0 \le \dot{|R|}(T) = \frac{R(T)\cdot\dot R(T)}{|R(T)|}$);
2. $v_\infty^2 := v_0^2 - \frac{24}{w_0} > 0$;
3. $E_{23}^{\max} := -\frac{769}{60} - \frac{9}{8} v_\infty^2 + \frac{27}{w_0} < 0$ and $\frac{20}{-E_{23}^{\max}} < r_*$;
4. $L_{\min} := |L_{23}(T)|_{\min} - \frac{20 r_*^2}{v_\infty}\left(\frac{1}{2 w_0^2} + \frac{c}{3 w_0^3}\right) > 0$, where $L_{23} = \mu_{23}(r \times \dot r)$.

**Proof (Bootstrap on $[T, \infty)$).** Let $t_* \in (T, \infty]$ be maximal such that $|r(t)| < r_*$, $|R(t)| \ge R_0$, and $|r(t)| > 0$ hold on $[T, t_*)$. On $[T, t_*)$, the triangle inequality gives $r_{12}(t), r_{13}(t) \ge |R(t)| - c \ge w_0 > 0$, so
$$\frac{d^2 |R|}{dt^2} \ge \frac{R \cdot \ddot R}{|R|} \ge -|\ddot R| \ge -\frac{16/3}{r_{12}^2} - \frac{20/3}{r_{13}^2} \ge -\frac{12}{(|R| - c)^2}.$$
While $\dot{|R|} > 0$, multiplying by $\dot{|R|}$ gives $\frac{d}{dt}\left(\frac{1}{2}\dot{|R|}^2 - \frac{12}{|R| - c}\right) \ge 0$, hence by Condition 2, $\dot{|R|}(t) \ge v_\infty > 0$ and $|R(t)| \ge R_0 + v_\infty (t - T) > R_0$ on $(T, t_*)$.

Next, exact energy conservation $E = E_{23}(t) + \frac{9}{8}|\dot R(t)|^2 - \frac{12}{r_{12}(t)} - \frac{15}{r_{13}(t)}$ together with $|\dot R| \ge \dot{|R|} \ge v_\infty$ and $r_{12}, r_{13} \ge w_0$ yields
$$E_{23}(t) = \frac{1}{2}\mu_{23}|\dot r(t)|^2 - \frac{20}{|r(t)|} \le E_{23}^{\max} < 0 \implies |r(t)| \le \frac{20}{-E_{23}^{\max}} < r_*.$$

Finally, since $r \times d_1 = r \times d_2 = -r \times R$, the binary tidal torque is
$$\dot L_{23} = \mu_{23}(r \times \ddot r) = \mu_{23} m_1 (-r \times R)\left(\frac{1}{r_{12}^3} - \frac{1}{r_{13}^3}\right).$$
Because $|r_{12} - r_{13}| \le |r| < r_*$ and $r_{12}, r_{13} \ge |R| - c$, the Mean Value Theorem on $x \mapsto x^{-3}$ gives $\left|r_{12}^{-3} - r_{13}^{-3}\right| \le 3 r_* (|R| - c)^{-4}$, so with $3 \mu_{23} m_1 = 20$ and $\dot{|R|} \ge v_\infty$:
$$\int_T^t |\dot L_{23}(s)|\,ds \le \frac{20 r_*^2}{v_\infty} \int_{R_0}^\infty \frac{u}{(u - c)^4}\,du = \frac{20 r_*^2}{v_\infty}\left(\frac{1}{2 w_0^2} + \frac{c}{3 w_0^3}\right).$$
By Condition 4, $|L_{23}(t)| \ge L_{\min} > 0$ on $[T, t_*)$. Using $E_{23}(t) = \frac{1}{2}\mu_{23}\dot{|r|}^2 + \frac{L_{23}^2}{2\mu_{23}|r|^2} - \frac{20}{|r|} < 0$ yields the strict positive lower bound
$$|r(t)| > \frac{L_{\min}^2}{40 \mu_{23}} = \frac{9 L_{\min}^2}{800} > 0.$$
Thus all three pairwise distances stay strictly bounded away from zero, $|r(t)|$ stays strictly below $r_*$, and $|R(t)|$ stays strictly above $R_0$ on $(T, t_*)$; by energy conservation velocities remain bounded, so the solution cannot blow up or hit the boundary of the bootstrap region at any finite $t_*$. Therefore $t_* = \infty$, establishing global non-collision, $|R(t)| \ge R_0 + v_\infty(t - T) \to \infty$, and $|r(t)| \le \frac{20}{-E_{23}^{\max}} < 1.6$ for all $t \ge T$. $\blacksquare$

At $T = 61.462609$, `run.py` certifies in 256-bit interval arithmetic:
- $R_0 \ge 7.3124$, $v_0 \ge 2.8232$, $v_\infty \ge 2.0578 > 0$,
- $E_{23}^{\max} \le -13.3774$, $|r(t)| \le 1.4951 < 1.6$,
- $|L_{23}(T)| \ge 0.7482$, $\Delta L \le 0.3294$, $L_{\min} \ge 0.4189 > 0$, $|r(t)| \ge 0.00197 > 0$.

## 4. Verification & Reproducibility

Run `python3 -I run.py` (Python 3.12+, NumPy, mpmath; single core, no network). On macOS arm64, it completes in ~401 s (~32 MB peak RSS) and prints `{"interval": ["1", "1"]}` on its final stdout line, matching `claim.json`.

*AI-assistance disclosure: Developed and verified with AI coding assistance; all numerical enclosures and algebraic inequalities are independently verified by `run.py`.*
