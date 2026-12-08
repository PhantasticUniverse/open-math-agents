import OMAStatements.S_mo_287931

namespace OMA287931Proof

open OMA.S_mo_287931

private lemma self_mem_inliers {n : ℕ} (a : Fin n → ℝ) {w : ℝ} (hw : 0 ≤ w) (i : Fin n) :
    i ∈ inliers a w (a i) := by
  classical
  simp only [inliers, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨0, ?_, ?_⟩ <;> simp [hw]

private lemma card_inliers_le_exists_start {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {w : ℝ} (s : ℝ) :
    ∃ j₀ : Fin n, (inliers a w s).card ≤ (inliers a w (a j₀)).card := by
  classical
  rcases (inliers a w s).eq_empty_or_nonempty with hemp | hne
  · refine ⟨⟨0, hn⟩, ?_⟩
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hmem : ∀ j ∈ inliers a w s, ∃ k : ℤ,
        s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧ a j + (k : ℝ) * (2 * Real.pi) ≤ s + w := by
      intro j hj
      simpa [inliers] using hj
    let kfun : Fin n → ℤ := fun j =>
      if h : j ∈ inliers a w s then (hmem j h).choose else 0
    have hk_spec : ∀ j ∈ inliers a w s,
        s ≤ a j + (kfun j : ℝ) * (2 * Real.pi) ∧
          a j + (kfun j : ℝ) * (2 * Real.pi) ≤ s + w := by
      intro j hj
      simp only [kfun, dif_pos hj]
      exact (hmem j hj).choose_spec
    let xfun : Fin n → ℝ := fun j => a j + (kfun j : ℝ) * (2 * Real.pi)
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image (inliers a w s) xfun hne
    refine ⟨j₀, Finset.card_le_card ?_⟩
    intro j hj
    have hj₀_bounds := hk_spec j₀ hj₀_mem
    have hj_bounds := hk_spec j hj
    have hle : xfun j₀ ≤ xfun j := hj₀_min j hj
    simp only [inliers, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨kfun j - kfun j₀, ?_, ?_⟩
    · push_cast
      have : a j₀ + (kfun j₀ : ℝ) * (2 * Real.pi) ≤ a j + (kfun j : ℝ) * (2 * Real.pi) := hle
      linarith
    · push_cast
      linarith [hj₀_bounds.1, hj_bounds.2]

private lemma sum_cos_sub_eq {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    (∑ j ∈ S, Real.cos (a j - b)) =
      (resultant a S).re * Real.cos b + (resultant a S).im * Real.sin b := by
  simp only [resultant, Real.cos_sub, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma sum_cos_sub_le_norm {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    (∑ j ∈ S, Real.cos (a j - b)) ≤ ‖resultant a S‖ := by
  rw [sum_cos_sub_eq]
  set z := resultant a S
  have hcs : (z.re * Real.cos b + z.im * Real.sin b) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (z.re * Real.sin b - z.im * Real.cos b) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [Real.sin_sq_add_cos_sq b]
  have hnorm_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

private lemma sum_cos_sub_arg_eq_norm {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ j ∈ S, Real.cos (a j - (resultant a S).arg)) = ‖resultant a S‖ := by
  rw [sum_cos_sub_eq]
  set z := resultant a S
  by_cases hz : z = 0
  · simp [hz]
  · have hre : z.re = ‖z‖ * Real.cos z.arg := by
      have := Complex.cos_arg hz
      have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      field_simp [hne] at this
      linarith
    have him : z.im = ‖z‖ * Real.sin z.arg := by
      have := Complex.sin_arg z
      have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      field_simp [hne] at this
      linarith
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq z.arg
    linear_combination ‖z‖ * hsc

private lemma main_proof :
    ∀ {n : ℕ}, 0 < n → ∀ (a : Fin n → ℝ) (w : ℝ),
      0 ≤ w → w < 2 * Real.pi →
      ∃ i : Fin n, let S := inliers a w (a i)
        S.Nonempty ∧ (∀ s : ℝ, (inliers a w s).card ≤ S.card) ∧
        ∀ b : ℝ, (∑ j ∈ S, Real.cos (a j - b)) ≤
          ∑ j ∈ S, Real.cos (a j - (resultant a S).arg) := by
  intro n hn a w hw _
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => (inliers a w (a j)).card) huniv
  refine ⟨i, ⟨i, self_mem_inliers a hw i⟩, ?_, ?_⟩
  · intro s
    obtain ⟨j₀, hj₀⟩ := card_inliers_le_exists_start hn a s
    exact le_trans hj₀ (hi_max j₀ (Finset.mem_univ j₀))
  · intro b
    rw [sum_cos_sub_arg_eq_norm]
    exact sum_cos_sub_le_norm a (inliers a w (a i)) b

end OMA287931Proof

theorem OMA.solution : type_of% @OMA.S_mo_287931.main :=
  OMA287931Proof.main_proof
