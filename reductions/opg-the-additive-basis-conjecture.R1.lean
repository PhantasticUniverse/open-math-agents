import OMAStatements.S_opg_the_additive_basis_conjecture

/-!
# Prime-Regime Reduction for the Additive Basis Conjecture

Splits the Jaeger–Linial–Payan–Tarsi Additive Basis Conjecture by prime `p`:
1. `p = 2`: discharged directly here with `c = 1`, since every scalar in `ZMod 2` is `0` or `1`,
   so any single basis of `(ZMod 2)^n` is already an additive basis.
2. `H1` (`p = 3`): proved via Yang Yu's June 2026 breakthrough (`arXiv:2510.01300v2`) with `c = 4`.
3. `H2` (`p ≥ 5`): the remaining open primes.
-/

namespace OMA.R_opg_the_additive_basis_conjecture_R1

/-- The `p = 3` case of the Additive Basis Conjecture (settled by Yang Yu, 2026, with `c = 4`). -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ)
    (b : Fin c → Module.Basis (Fin n) (ZMod 3) (Fin n → ZMod 3)) (v : Fin n → ZMod 3),
      ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v

/-- The remaining open regime `p ≥ 5` of the Additive Basis Conjecture. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ c : ℕ, ∀ (n : ℕ)
    (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
      ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v

/-- For `p = 2`, a single basis (`c = 1`) is already an additive basis. -/
lemma case_two :
    ∃ c : ℕ, ∀ (n : ℕ)
      (b : Fin c → Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2),
        ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  refine ⟨1, fun n b v => ?_⟩
  let b0 := b 0
  let S : Finset (Fin 1 × Fin n) :=
    (Finset.univ.filter (fun j : Fin n => b0.repr v j = 1)).image (fun j => (0, j))
  refine ⟨S, ?_⟩
  have hinj : Function.Injective (fun j : Fin n => ((0 : Fin 1), j)) := fun _ _ h =>
    congrArg Prod.snd h
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  have hrepr : v = ∑ j : Fin n, b0.repr v j • b0 j := (b0.sum_repr v).symm
  rw [hrepr]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have hc : b0.repr v j = 0 ∨ b0.repr v j = 1 := by
    generalize b0.repr v j = c
    fin_cases c
    · left; rfl
    · right; rfl
  rcases hc with h0 | h1
  · simp [h0]
  · simp [h1, b0]

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_additive_basis_conjecture.main := by
  intro h1 h2 p hp
  have h2le : 2 ≤ p := hp.two_le
  by_cases hp2 : p = 2
  · subst hp2; exact case_two
  · by_cases hp3 : p = 3
    · subst hp3; exact h1
    · have hp5 : 5 ≤ p := by
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      exact h2 p hp hp5

end OMA.R_opg_the_additive_basis_conjecture_R1
