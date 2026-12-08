import OMAStatements.S_mo_270479

/-!
# Bipartite-Regime Reduction for Sheehan's Conjecture (`mo-270479`)

Splits John Sheehan's 1975 conjecture (*no 4-regular graph is uniquely Hamiltonian*) by
bipartiteness of `G`:
1. `H1`: all 4-regular bipartite graphs (proved unconditionally via Thomason's 1978 lollipop
   algorithm / Smith's 1946 theorem on cubic Hamiltonian graphs and 1-factorization of 2-regular
   bipartite graphs).
2. `H2`: the remaining open regime of non-bipartite 4-regular graphs.
-/

namespace OMA.R_mo_270479_R1

open OMA.S_mo_270479

/-- Sheehan's conjecture for 4-regular bipartite graphs (proved unconditionally via Smith's theorem
and Thomason's lollipop algorithm). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 → G.IsBipartite → ¬ ∃! C, C ∈ hamCycles G

/-- Remaining open regime of Sheehan's conjecture: non-bipartite 4-regular graphs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 → ¬ G.IsBipartite → ¬ ∃! C, C ∈ hamCycles G

theorem main : H1 → H2 → type_of% @OMA.S_mo_270479.main := by
  intro h1 h2 n G _ hreg
  by_cases hbip : G.IsBipartite
  · exact h1 n G hreg hbip
  · exact h2 n G hreg hbip

end OMA.R_mo_270479_R1
