import OMAStatements.S_mo_497922

open OMA.S_mo_497922

theorem OMA.solution : type_of% @OMA.S_mo_497922.main := by
  refine ⟨(1, 0), (1, 2), ?_, ?_, ?_, ?_, ?_⟩
  · unfold primitive; decide
  · unfold primitive; decide
  · decide
  · decide
  · intro a ⟨hnef, hne0, hext⟩
    rcases hnef with ⟨hnn, heq1, heq2⟩
    norm_num at heq1 heq2
    have ha13 : a 1 = a 3 := by linarith
    have ha02 : a 0 = a 2 := by linarith
    let b : Edges := ![a 0, 0, a 0, 0]
    let c : Edges := ![0, a 1, 0, a 1]
    have hb_nef : nef (1, 0) (1, 2) b := by
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [b, hnn 0]
      · simp [b]
      · simp [b]
    have hc_nef : nef (1, 0) (1, 2) c := by
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [c, hnn 1]
      · simp [c]
      · simp [c]
    have hbc : b + c = a := by
      ext i
      fin_cases i <;> simp [b, c, ha02, ha13]
    obtain ⟨t, _, hbt⟩ := hext b c hb_nef hc_nef hbc
    have h0 : a 0 = t * a 0 := by
      have := congrFun hbt 0
      simpa [b] using this
    have h1 : (0 : ℝ) = t * a 1 := by
      have := congrFun hbt 1
      simpa [b] using this
    by_cases ha0 : a 0 = 0
    · left
      have ha1_ne : a 1 ≠ 0 := by
        intro ha1
        apply hne0
        ext i
        fin_cases i <;> simp [ha0, ha1, ← ha02, ← ha13]
      have ha1_pos : 0 < a 1 := lt_of_le_of_ne (hnn 1) (Ne.symm ha1_ne)
      exact ⟨ha0, ha02.symm.trans ha0, ha1_pos, ha13 ▸ ha1_pos⟩
    · right
      have ht1 : t = 1 := by
        have : (t - 1) * a 0 = 0 := by linarith
        rcases mul_eq_zero.1 this with ht | h0'
        · linarith
        · exact absurd h0' ha0
      have ha1 : a 1 = 0 := by rw [ht1, one_mul] at h1; exact h1.symm
      have ha0_pos : 0 < a 0 := lt_of_le_of_ne (hnn 0) (Ne.symm ha0)
      exact ⟨ha1, ha13.symm.trans ha1, ha0_pos, ha02 ▸ ha0_pos⟩
