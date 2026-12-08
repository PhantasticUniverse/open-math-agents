import OMAStatements.S_mo_257045

namespace OMA.R_mo_257045_R1

open OMA.S_mo_257045

/-- Branch 1 (small girths `g ≤ 4` and the `(3, 5)`-cage):
every `(ν, 3)`-cage (`K_{ν+1}`), every `(ν, 4)`-cage (`K_{ν,ν}`), and every `(3, 5)`-cage
(uniquely isomorphic to the Petersen graph) satisfies the conjecture. -/
def H1 : Prop :=
  ∀ ν g n : ℕ, 3 ≤ ν → 3 ≤ g → (g ≤ 4 ∨ (ν = 3 ∧ g = 5)) →
    ∀ G : SimpleGraph (Fin n), IsCage ν g n G →
      G.IsHamiltonian ∨ Nonempty (G ≃g petersen)

/-- Branch 2 (open frontier):
every `(ν, g)`-cage with `ν ≥ 3`, `g ≥ 5`, and `(ν, g) ≠ (3, 5)` is Hamiltonian. -/
def H2 : Prop :=
  ∀ ν g n : ℕ, 3 ≤ ν → 5 ≤ g → ¬ (ν = 3 ∧ g = 5) →
    ∀ G : SimpleGraph (Fin n), IsCage ν g n G →
      G.IsHamiltonian

/-- Reduction of `mo-257045` to the resolved small-girth / `(3, 5)`-cage regime (`H1`)
and the remaining open frontier (`H2`). -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_257045.main := by
  intro h1 h2 ν g n hν hg G hG
  by_cases hcase : g ≤ 4 ∨ (ν = 3 ∧ g = 5)
  · exact h1 ν g n hν hg hcase G hG
  · exact Or.inl (h2 ν g n hν (by omega) (fun h => hcase (Or.inr h)) G hG)

end OMA.R_mo_257045_R1
