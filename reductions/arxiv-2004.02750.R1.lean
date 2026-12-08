import OMAStatements.S_arxiv_2004_02750

namespace OMA.R_arxiv_2004_02750_R1

open OMA.S_arxiv_2004_02750

/-- Branch 1 (powers of two `n = 2^a`):
every even hypercube `Q_{2^(a+1)}` admits a highly symmetric Hamilton decomposition. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ a : ℕ, n = 2 ^ a) →
    ∃ (u : Fin (2 * n) → Bool) (p : (Q (2 * n)).Walk u u),
      p.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
        (∀ i j, i ≠ j → Disjoint (p.edges.toFinset.image (Sym2.map (act (τ i))))
          (p.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
        ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ p.edges.toFinset.image (Sym2.map (act (τ i)))

/-- Branch 2 (non-powers of two):
remaining even hypercubes `Q_{2n}` where `n` is not a power of `2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ a : ℕ, n = 2 ^ a) →
    ∃ (u : Fin (2 * n) → Bool) (p : (Q (2 * n)).Walk u u),
      p.IsHamiltonianCycle ∧ ∃ τ : Fin n → Equiv.Perm (Fin (2 * n)),
        (∀ i j, i ≠ j → Disjoint (p.edges.toFinset.image (Sym2.map (act (τ i))))
          (p.edges.toFinset.image (Sym2.map (act (τ j))))) ∧
        ∀ e ∈ (Q (2 * n)).edgeSet, ∃ i, e ∈ p.edges.toFinset.image (Sym2.map (act (τ i)))

/-- Reduction of `arxiv-2004.02750` into powers of two (`H1`) and non-powers of two (`H2`). -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_02750.main := by
  intro h1 h2 n hn
  by_cases hpow : ∃ a : ℕ, n = 2 ^ a
  · exact h1 n hn hpow
  · exact h2 n hn hpow

end OMA.R_arxiv_2004_02750_R1
