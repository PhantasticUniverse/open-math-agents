import OMAStatements.S_mo_434375

open OMA.S_mo_434375

namespace OMA_mo_434375_Helper

private def actA : OMA.S_mo_434375.Action V V where
  act g x := (g.1 + x.1, g.2 + x.2)
  zero_act x := by ext <;> simp
  add_act g h x := by ext <;> simp [add_assoc]

private def actB : OMA.S_mo_434375.Action V V where
  act g x := (g.1 + g.2 + x.1, x.2)
  zero_act x := by ext <;> simp
  add_act g h x := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; abel) rfl

private lemma card_basis_A : (basis actA).card = 1 := by
  decide

private lemma card_basis_B : (basis actB).card = 4 := by
  decide

end OMA_mo_434375_Helper

theorem OMA.solution : type_of% @OMA.S_mo_434375.main := by
  refine ⟨OMA_mo_434375_Helper.actA, OMA_mo_434375_Helper.actB, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Equiv.refl V, fun g x => ?_⟩
    simp [OMA_mo_434375_Helper.actA, OMA_mo_434375_Helper.actB]
  · refine ⟨Equiv.prodComm C C, fun h x => ?_⟩
    simp [OMA_mo_434375_Helper.actA, OMA_mo_434375_Helper.actB]
  · rw [Module.finrank_pi, Fintype.card_coe, OMA_mo_434375_Helper.card_basis_A]
  · rw [Module.finrank_pi, Fintype.card_coe, OMA_mo_434375_Helper.card_basis_B]
  · rintro ⟨e⟩
    have hlin : K0 OMA_mo_434375_Helper.actA ≃ₗ[ℤ] K0 OMA_mo_434375_Helper.actB :=
      e.toIntLinearEquiv
    have hr := hlin.finrank_eq
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe,
      OMA_mo_434375_Helper.card_basis_A, OMA_mo_434375_Helper.card_basis_B] at hr
    omega
