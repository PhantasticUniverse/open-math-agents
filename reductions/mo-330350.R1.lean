import OMAStatements.S_mo_330350

namespace OMA.R_mo_330350_R1

open OMA.S_mo_330350

/-- Branch 1 (resolved classical regimes of Erdős–Faber–Lovász):
every instance with `k ≤ 4`, OR every vertex in at most `2` cliques (the line-graph /
`K_k` edge-coloring regime), OR at most `k` shared vertices (vertices in `≥ 2` cliques),
is `k`-colorable. -/
def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (C : Fin k → Finset V), 1 ≤ k →
    (∀ i, (C i).card = k) → (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (k ≤ 4 ∨
      (∀ v : V, (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card ≤ 2) ∨
      (Finset.univ.filter (fun v : V => 2 ≤ (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card)).card ≤ k) →
    (unionGraph C).Colorable k

/-- Branch 2 (open core of Erdős–Faber–Lovász):
instances with `k ≥ 5`, at least one vertex lying in `≥ 3` cliques, and strictly more
than `k` shared vertices. -/
def H2 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (C : Fin k → Finset V), 5 ≤ k →
    (∀ i, (C i).card = k) → (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∃ v : V, 3 ≤ (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card) →
    k < (Finset.univ.filter (fun v : V => 2 ≤ (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card)).card →
    (unionGraph C).Colorable k

/-- Reduction of the Erdős–Faber–Lovász conjecture (`mo-330350`) to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_330350.main := by
  intro h1 h2 k V _ _ C hk hcard hinter
  by_cases hcase : k ≤ 4 ∨
      (∀ v : V, (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card ≤ 2) ∨
      (Finset.univ.filter (fun v : V => 2 ≤ (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card)).card ≤ k
  · exact h1 k V C hk hcard hinter hcase
  · have hk5 : 5 ≤ k := by
      by_contra hlt; exact hcase (Or.inl (by omega))
    have hdeg3 : ∃ v : V, 3 ≤ (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card := by
      by_contra hno
      apply hcase; right; left; intro v
      by_contra hgt
      exact hno ⟨v, by omega⟩
    have hS : k < (Finset.univ.filter (fun v : V => 2 ≤ (Finset.univ.filter (fun i : Fin k => v ∈ C i)).card)).card := by
      by_contra hle
      exact hcase (Or.inr (Or.inr (by omega)))
    exact h2 k V C hk5 hcard hinter hdeg3 hS

end OMA.R_mo_330350_R1
