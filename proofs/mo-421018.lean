import OMAStatements.S_mo_421018

theorem OMA.solution : type_of% @OMA.S_mo_421018.main := by
  intro 𝕜 E _ _ _ H1 H2 h21 A B A2 hB hA2 hsym hsurj v ⟨vstar, hv⟩
  obtain ⟨w, hw⟩ := hsurj vstar
  have hzero : ∀ y : E, inner 𝕜 (v - (B w : E)) y = 0 := by
    intro y
    obtain ⟨u, rfl⟩ := hsurj y
    rw [inner_sub_left, hv u, ← hw, hA2 w, hA2 u, ← hB u, hsym (B w) (B u), sub_self]
  have hnorm : inner 𝕜 (v - (B w : E)) (v - (B w : E)) = 0 := hzero (v - (B w : E))
  have heq : v - (B w : E) = 0 := inner_self_eq_zero.1 hnorm
  have hv_eq : v = (B w : E) := sub_eq_zero.1 heq
  rw [hv_eq]
  exact (B w).property
