import OMAStatements.S_mo_386702

open CategoryTheory CategoryTheory.Limits OMA.S_mo_386702

theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C _ _ O A dom cod m hd hc
  dsimp only
  have h1 : ∀ (W : C) (f g h : W ⟶ A) (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom),
      tripleL dom cod f g h hfg hgh ≫ (pullbackAssoc cod dom cod dom).hom =
        tripleR dom cod f g h hfg hgh := by
    intro W f g h hfg hgh
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackAssoc_hom_fst]
      simp only [tripleL, tripleR, pullback.lift_fst_assoc, pullback.lift_fst]
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullbackAssoc_hom_snd_fst]
        simp only [tripleL, tripleR, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd]
      · rw [Category.assoc, Category.assoc, pullbackAssoc_hom_snd_snd]
        simp only [tripleL, tripleR, pullback.lift_snd]
  refine ⟨h1, ?_, ?_⟩
  · constructor
    · intro h
      rw [h, Iso.inv_hom_id_assoc]
    · intro h
      rw [← h, Iso.hom_inv_id_assoc]
  · constructor
    · intro h W f g h' hfg hgh
      rw [h, ← Category.assoc, h1 W f g h' hfg hgh]
    · intro h
      let f : L dom cod ⟶ A := l12 dom cod ≫ pullback.fst cod dom
      let g : L dom cod ⟶ A := l12 dom cod ≫ pullback.snd cod dom
      let h' : L dom cod ⟶ A := l3 dom cod
      have hfg : f ≫ cod = g ≫ dom := by
        dsimp only [f, g]
        rw [Category.assoc, Category.assoc, pullback.condition]
      have hgh : g ≫ cod = h' ≫ dom := by
        dsimp only [g, h', l12, l3]
        rw [Category.assoc]
        exact pullback.condition (f := pullback.snd cod dom ≫ cod) (g := dom)
      have hL : tripleL dom cod f g h' hfg hgh = 𝟙 (L dom cod) := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp only [tripleL, Category.id_comp, Category.assoc]
            rw [pullback.lift_fst_assoc, pullback.lift_fst]
          · simp only [tripleL, Category.id_comp, Category.assoc]
            rw [pullback.lift_fst_assoc, pullback.lift_snd]
        · simp only [tripleL, Category.id_comp]
          exact pullback.lift_snd _ _ _
      have hR : tripleR dom cod f g h' hfg hgh = (pullbackAssoc cod dom cod dom).hom := by
        rw [← h1 (L dom cod) f g h' hfg hgh, hL, Category.id_comp]
      have heq := h (L dom cod) f g h' hfg hgh
      rw [hL, hR, Category.id_comp] at heq
      exact heq
