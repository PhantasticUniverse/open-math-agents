import OMAStatements.S_arxiv_2004_00035

/-!
# Girth-Regime Reduction for McCarty's Conjecture 4 (`arxiv-2004.00035`)

Splits Rose McCarty's Conjecture 4 (*"Dense induced subgraphs of dense bipartite graphs"*,
`arXiv:2004.00035`, *SIAM J. Discrete Math.* 2021) by the target girth `k`:
1. `H1`: girth at most `6` (McCarty's Theorem 1, proved unconditionally for all `t ∈ ℕ` and all
   finite bipartite graphs).
2. `H2`: the remaining open regime of girth at least `7`.
-/

namespace OMA.R_arxiv_2004_00035_R1

open OMA.S_arxiv_2004_00035

/-- McCarty's Theorem 1: large average degree in a bipartite graph forces either a `K_{t,t}`-subgraph
or an induced subgraph of average degree at least `t` and girth at least `6`. -/
def H1 : Prop :=
  ∃ f₁ : ℕ → ℕ, ∀ t : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsBipartite → (f₁ t : ℚ) ≤ avgDegree G →
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
        ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
          (6 : ℕ∞) ≤ (G.induce s).egirth

/-- Remaining open regime of McCarty's Conjecture 4: target girth `k ≥ 7`. -/
def H2 : Prop :=
  ∃ f₂ : ℕ → ℕ → ℕ, ∀ t k : ℕ, 7 ≤ k → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsBipartite → (f₂ t k : ℚ) ≤ avgDegree G →
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
        ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
          (k : ℕ∞) ≤ (G.induce s).egirth

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_00035.main := by
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  refine ⟨fun t k => if k ≤ 6 then f₁ t else f₂ t k, ?_⟩
  intro t k V _ G hbip havg
  dsimp only at havg
  by_cases hk : k ≤ 6
  · rw [if_pos hk] at havg
    rcases hf₁ t V G hbip havg with hK | ⟨s, hdeg, hgirth⟩
    · exact Or.inl hK
    · refine Or.inr ⟨s, hdeg, le_trans ?_ hgirth⟩
      exact_mod_cast hk
  · rw [if_neg hk] at havg
    exact hf₂ t k (by omega) V G hbip havg

end OMA.R_arxiv_2004_00035_R1
