import OMAStatements.S_mo_222534

open MeasureTheory Set Filter

namespace OMA_mo_222534_Helper

private lemma rpow_add_le_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (x + y) ^ p ≤ x ^ p + y ^ p := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    simp only [add_zero]
    by_cases hp : p = 0
    · subst hp; norm_num
    · rw [Real.zero_rpow hp]; norm_num
  · have h1 : x / (x + y) ≤ (x / (x + y)) ^ p := by
      have h0 : 0 ≤ x / (x + y) := div_nonneg hx hpos.le
      have hle1 : x / (x + y) ≤ 1 := (div_le_one hpos).2 (by linarith)
      calc x / (x + y) = (x / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x / (x + y)) ^ p := Real.rpow_le_rpow_of_exponent_ge' h0 hle1 hp0 hp1
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ p := by
      have h0 : 0 ≤ y / (x + y) := div_nonneg hy hpos.le
      have hle1 : y / (x + y) ≤ 1 := (div_le_one hpos).2 (by linarith)
      calc y / (x + y) = (y / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (y / (x + y)) ^ p := Real.rpow_le_rpow_of_exponent_ge' h0 hle1 hp0 hp1
    rw [Real.div_rpow hx hpos.le] at h1
    rw [Real.div_rpow hy hpos.le] at h2
    have hsum : (x + y) / (x + y) ≤ (x ^ p + y ^ p) / (x + y) ^ p := by
      rw [add_div, add_div]
      exact add_le_add h1 h2
    rw [div_self hpos.ne'] at hsum
    have hpow_pos : 0 < (x + y) ^ p := Real.rpow_pos_of_pos hpos p
    have hmul := (le_div_iff₀ hpow_pos).1 hsum
    linarith

private lemma sq_le_mul_of_forall_amgm {X A B : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ c : ℝ, 0 < c → X ≤ A / (2 * c) + c * B / 2) :
    X ^ 2 ≤ A * B := by
  by_cases hB0 : B = 0
  · subst hB0
    have hX0 : X ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have hc : 0 < (A + 1) / X := div_pos (by linarith) hlt
      have h1 := h ((A + 1) / X) hc
      simp only [mul_zero, zero_div, add_zero] at h1
      have h2 : A / (2 * ((A + 1) / X)) = A * X / (2 * (A + 1)) := by field_simp
      rw [h2] at h1
      have h3 : X * (2 * (A + 1)) ≤ A * X := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (A + 1))).1 h1
      nlinarith
    have hXeq : X = 0 := le_antisymm hX0 hX
    rw [hXeq]; norm_num
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    by_cases hA0 : A = 0
    · subst hA0
      have hX0 : X ≤ 0 := by
        by_contra hlt
        push Not at hlt
        have hc : 0 < X / B := div_pos hlt hBpos
        have h1 := h (X / B) hc
        simp only [zero_div, zero_add] at h1
        have h2 : X / B * B / 2 = X / 2 := by field_simp
        linarith
      have hXeq : X = 0 := le_antisymm hX0 hX
      rw [hXeq]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hc : 0 < Real.sqrt (A / B) := Real.sqrt_pos.2 (div_pos hApos hBpos)
      have h1 := h (Real.sqrt (A / B)) hc
      have hsq : Real.sqrt (A / B) ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA hB)
      have hmul : A / (2 * Real.sqrt (A / B)) + Real.sqrt (A / B) * B / 2 = Real.sqrt (A * B) := by
        have hne : Real.sqrt (A / B) ≠ 0 := hc.ne'
        have hrt : Real.sqrt (A / B) * B = Real.sqrt (A * B) := by
          rw [Real.sqrt_div hA, div_mul_eq_mul_div, Real.sqrt_mul hA]
          have hBrt : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
          field_simp
          rw [Real.sq_sqrt hB]
        have hrt2 : A / Real.sqrt (A / B) = Real.sqrt (A * B) := by
          rw [Real.sqrt_div hA, div_div_eq_mul_div, Real.sqrt_mul hA]
          have hArt : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hApos).ne'
          field_simp
          rw [Real.sq_sqrt hA]
        calc A / (2 * Real.sqrt (A / B)) + Real.sqrt (A / B) * B / 2
            = (A / Real.sqrt (A / B)) / 2 + (Real.sqrt (A / B) * B) / 2 := by ring
          _ = Real.sqrt (A * B) / 2 + Real.sqrt (A * B) / 2 := by rw [hrt, hrt2]
          _ = Real.sqrt (A * B) := by ring
      rw [hmul] at h1
      calc X ^ 2 ≤ Real.sqrt (A * B) ^ 2 := by nlinarith [Real.sqrt_nonneg (A * B)]
        _ = A * B := Real.sq_sqrt (mul_nonneg hA hB)

private lemma integral_rpow_Ioc {p T : ℝ} (hp : -1 < p) (hT : 0 ≤ T) :
    ∫ t in Ioc (0 : ℝ) T, t ^ p = T ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hT]
  rw [integral_rpow (Or.inl hp)]
  rw [Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_rpow_Ioc {p T : ℝ} (hp : -1 < p) (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ => t ^ p) (Ioc 0 T) volume := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ p) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' hp
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hi

private lemma pointwise_trace_bound {s a : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2)
    (ha : 1 ≤ a) {u v : ℝ → ℂ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hac : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable v volume 0 b ∧ u b = u 0 + ∫ t in (0 : ℝ)..b, v t) :
    ENNReal.ofReal (a ^ (1 - 2 * s) * ‖u 0‖ ^ 2) ≤
      ENNReal.ofReal (max (2 * (1 + 2 * s)) (2 / (1 - 2 * s))) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * (a ^ 2 * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) := by
  set C1 : ℝ := max (2 * (1 + 2 * s)) (2 / (1 - 2 * s))
  have hC1_pos : 0 < C1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set E : ENNReal :=
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * (a ^ 2 * ‖u t‖ ^ 2 + ‖v t‖ ^ 2))
  by_cases hEtop : E = ⊤
  · rw [hEtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC1_pos).ne']
    exact le_top
  · have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    set gu : ℝ → ℝ := fun t => t ^ (2 * s) * ‖u t‖ ^ 2
    set gv : ℝ → ℝ := fun t => t ^ (2 * s) * ‖v t‖ ^ 2
    set g : ℝ → ℝ := fun t => t ^ (2 * s) * (a ^ 2 * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)
    have hgu_meas : Measurable gu :=
      (measurable_id.pow_const (2 * s)).mul (hu_meas.norm.pow_const 2)
    have hgv_meas : Measurable gv :=
      (measurable_id.pow_const (2 * s)).mul (hv_meas.norm.pow_const 2)
    have hg_meas : Measurable g :=
      (measurable_id.pow_const (2 * s)).mul
        ((measurable_const.mul (hu_meas.norm.pow_const 2)).add (hv_meas.norm.pow_const 2))
    have hgu_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ gu t := fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (sq_nonneg _)
    have hgv_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ gv t := fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (sq_nonneg _)
    have hg_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (by positivity)
    have hg_int : IntegrableOn g (Ioi 0) volume := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)]
      exact lt_top_iff_ne_top.2 hEtop
    have hgu_int : IntegrableOn gu (Ioi 0) volume := by
      refine hg_int.mono' hgu_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hgu_nn t ht)]
      have ha2 : 1 ≤ a ^ 2 := by nlinarith
      have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg (le_of_lt ht) _
      dsimp only [gu, g]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u t‖, sq_nonneg ‖v t‖]) htp
    have hgv_int : IntegrableOn gv (Ioi 0) volume := by
      refine hg_int.mono' hgv_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hgv_nn t ht)]
      have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg (le_of_lt ht) _
      dsimp only [gv, g]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u t‖, sq_nonneg ‖v t‖]) htp
    set Iu : ℝ := ∫ t in Ioi (0 : ℝ), gu t
    set Iv : ℝ := ∫ t in Ioi (0 : ℝ), gv t
    have hIu_nn : 0 ≤ Iu := setIntegral_nonneg measurableSet_Ioi hgu_nn
    have hIv_nn : 0 ≤ Iv := setIntegral_nonneg measurableSet_Ioi hgv_nn
    have hE_eq : E = ENNReal.ofReal (a ^ 2 * Iu + Iv) := by
      have hg_eq : g = fun t => a ^ 2 * gu t + gv t := by
        ext t; dsimp only [g, gu, gv]; ring
      have h1 : ∫ t in Ioi (0 : ℝ), g t = a ^ 2 * Iu + Iv := by
        rw [hg_eq, integral_add (hgu_int.const_mul (a ^ 2)) hgv_int, integral_const_mul]
      rw [← h1]
      exact (ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)).symm
    rw [hE_eq, ← ENNReal.ofReal_mul hC1_pos.le]
    apply ENNReal.ofReal_le_ofReal
    set T : ℝ := 1 / a
    have hT_pos : 0 < T := div_pos one_pos ha_pos
    have hIoc_sub : Ioc (0 : ℝ) T ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
    have hpoint : ∀ t ∈ Ioc (0 : ℝ) T,
        ‖u 0‖ ^ 2 ≤ 2 * ‖u t‖ ^ 2 + 2 * (T ^ (1 - 2 * s) / (1 - 2 * s)) * Iv := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have ht_le : t ≤ T := ht.2
      have hsub : Ioc (0 : ℝ) t ⊆ Ioi (0 : ℝ) := fun _ hτ => hτ.1
      have hgv_t : IntegrableOn gv (Ioc 0 t) volume := hgv_int.mono_set hsub
      have hpow_t : IntegrableOn (fun τ : ℝ => τ ^ (-2 * s)) (Ioc 0 t) volume :=
        integrableOn_rpow_Ioc (by linarith) ht_pos.le
      have hv_norm_int : IntegrableOn (fun τ => ‖v τ‖) (Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).1 (hac t ht_pos.le).1.norm
      have hcs : (∫ τ in Ioc (0 : ℝ) t, ‖v τ‖) ^ 2 ≤ (t ^ (1 - 2 * s) / (1 - 2 * s)) * Iv := by
        have hXnn : 0 ≤ ∫ τ in Ioc (0 : ℝ) t, ‖v τ‖ :=
          setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)
        have hAnn : 0 ≤ t ^ (1 - 2 * s) / (1 - 2 * s) :=
          div_nonneg (Real.rpow_nonneg ht_pos.le _) (by linarith)
        refine sq_le_mul_of_forall_amgm hXnn hAnn hIv_nn (fun c hc => ?_)
        have hle_pt : ∀ τ ∈ Ioc (0 : ℝ) t,
            ‖v τ‖ ≤ (1 / (2 * c)) * τ ^ (-2 * s) + (c / 2) * gv τ := by
          intro τ hτ
          have hτ_pos : 0 < τ := hτ.1
          have h1 : 0 ≤ (τ ^ (-s) / Real.sqrt c - Real.sqrt c * (τ ^ s * ‖v τ‖)) ^ 2 :=
            sq_nonneg _
          have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
          have hτ1 : (τ ^ (-s)) ^ 2 = τ ^ (-2 * s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le]; congr 1; ring
          have hτ2 : (τ ^ s) ^ 2 = τ ^ (2 * s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le]; congr 1; ring
          have hτ3 : τ ^ (-s) * τ ^ s = 1 := by
            rw [← Real.rpow_add hτ_pos, neg_add_cancel, Real.rpow_zero]
          have hsqc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
          have hexp : (τ ^ (-s) / Real.sqrt c - Real.sqrt c * (τ ^ s * ‖v τ‖)) ^ 2 =
              (1 / c) * τ ^ (-2 * s) + c * gv τ - 2 * ‖v τ‖ := by
            have : (τ ^ (-s) / Real.sqrt c) ^ 2 = (1 / c) * τ ^ (-2 * s) := by
              rw [div_pow, hτ1, hcsq]; ring
            have : (Real.sqrt c * (τ ^ s * ‖v τ‖)) ^ 2 = c * gv τ := by
              rw [mul_pow, mul_pow, hcsq, hτ2]
            have : 2 * (τ ^ (-s) / Real.sqrt c) * (Real.sqrt c * (τ ^ s * ‖v τ‖)) = 2 * ‖v τ‖ := by
              field_simp [hsqc_ne]
              rw [hτ3, one_mul]
            linarith [sub_sq (τ ^ (-s) / Real.sqrt c) (Real.sqrt c * (τ ^ s * ‖v τ‖))]
          have hdiv2 : (1 / c) * τ ^ (-2 * s) / 2 = (1 / (2 * c)) * τ ^ (-2 * s) := by ring
          linarith
        have hint_rhs : IntegrableOn (fun τ => (1 / (2 * c)) * τ ^ (-2 * s) + (c / 2) * gv τ)
            (Ioc 0 t) volume := (hpow_t.const_mul _).add (hgv_t.const_mul _)
        have hstep1 : ∫ τ in Ioc (0 : ℝ) t, ‖v τ‖ ≤
            ∫ τ in Ioc (0 : ℝ) t, ((1 / (2 * c)) * τ ^ (-2 * s) + (c / 2) * gv τ) :=
          setIntegral_mono_on hv_norm_int hint_rhs measurableSet_Ioc hle_pt
        rw [integral_add (hpow_t.const_mul _) (hgv_t.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_rpow_Ioc (by linarith) ht_pos.le] at hstep1
        have hgv_le : ∫ τ in Ioc (0 : ℝ) t, gv τ ≤ Iv :=
          setIntegral_mono_set hgv_int (ae_restrict_of_forall_mem measurableSet_Ioi hgv_nn)
            (Eventually.of_forall hsub)
        have hring1 : -2 * s + 1 = 1 - 2 * s := by ring
        rw [hring1] at hstep1
        have hstep2 : (c / 2) * (∫ τ in Ioc (0 : ℝ) t, gv τ) ≤ c * Iv / 2 := by
          have : (c / 2) * (∫ τ in Ioc (0 : ℝ) t, gv τ) ≤ (c / 2) * Iv :=
            mul_le_mul_of_nonneg_left hgv_le (by linarith)
          linarith
        have hstep3 : (1 / (2 * c)) * (t ^ (1 - 2 * s) / (1 - 2 * s)) =
            (t ^ (1 - 2 * s) / (1 - 2 * s)) / (2 * c) := by ring
        linarith
      have hpow_mono : t ^ (1 - 2 * s) ≤ T ^ (1 - 2 * s) :=
        Real.rpow_le_rpow ht_pos.le ht_le (by linarith)
      have hcs' : (∫ τ in Ioc (0 : ℝ) t, ‖v τ‖) ^ 2 ≤ (T ^ (1 - 2 * s) / (1 - 2 * s)) * Iv :=
        hcs.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hpow_mono (by linarith)) hIv_nn)
      have hu0_eq : u 0 = u t - ∫ τ in (0 : ℝ)..t, v τ := by
        have := (hac t ht_pos.le).2
        exact eq_sub_of_add_eq this.symm
      have hnorm : ‖u 0‖ ≤ ‖u t‖ + ∫ τ in Ioc (0 : ℝ) t, ‖v τ‖ := by
        rw [hu0_eq]
        calc ‖u t - ∫ τ in (0 : ℝ)..t, v τ‖
            ≤ ‖u t‖ + ‖∫ τ in (0 : ℝ)..t, v τ‖ := norm_sub_le _ _
          _ ≤ ‖u t‖ + ∫ τ in (0 : ℝ)..t, ‖v τ‖ :=
              add_le_add_right (intervalIntegral.norm_integral_le_integral_norm ht_pos.le) _
          _ = ‖u t‖ + ∫ τ in Ioc (0 : ℝ) t, ‖v τ‖ := by
              rw [intervalIntegral.integral_of_le ht_pos.le]
      have hsq : ‖u 0‖ ^ 2 ≤ 2 * ‖u t‖ ^ 2 + 2 * (∫ τ in Ioc (0 : ℝ) t, ‖v τ‖) ^ 2 := by
        have h1 : 0 ≤ (‖u t‖ - ∫ τ in Ioc (0 : ℝ) t, ‖v τ‖) ^ 2 := sq_nonneg _
        have h2 : ‖u 0‖ ^ 2 ≤ (‖u t‖ + ∫ τ in Ioc (0 : ℝ) t, ‖v τ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith
      linarith
    have hpow_T : IntegrableOn (fun t : ℝ => t ^ (2 * s)) (Ioc 0 T) volume :=
      integrableOn_rpow_Ioc (by linarith) hT_pos.le
    have hgu_T : IntegrableOn gu (Ioc 0 T) volume := hgu_int.mono_set hIoc_sub
    have hmul_int : ∫ t in Ioc (0 : ℝ) T, t ^ (2 * s) * ‖u 0‖ ^ 2 ≤
        ∫ t in Ioc (0 : ℝ) T,
          (2 * gu t + (2 * (T ^ (1 - 2 * s) / (1 - 2 * s)) * Iv) * t ^ (2 * s)) := by
      refine setIntegral_mono_on (hpow_T.mul_const _)
        ((hgu_T.const_mul 2).add (hpow_T.const_mul _)) measurableSet_Ioc (fun t ht => ?_)
      have htp : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht.1.le _
      have hp := hpoint t ht
      dsimp only [gu]
      nlinarith
    rw [integral_mul_const, integral_add (hgu_T.const_mul 2) (hpow_T.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_rpow_Ioc (by linarith) hT_pos.le] at hmul_int
    have hgu_le : ∫ t in Ioc (0 : ℝ) T, gu t ≤ Iu :=
      setIntegral_mono_set hgu_int (ae_restrict_of_forall_mem measurableSet_Ioi hgu_nn)
        (Eventually.of_forall hIoc_sub)
    have hcomb : T ^ (2 * s + 1) / (2 * s + 1) * ‖u 0‖ ^ 2 ≤
        2 * Iu + 2 * (T ^ (1 - 2 * s) / (1 - 2 * s)) * Iv * (T ^ (2 * s + 1) / (2 * s + 1)) := by
      linarith
    have hTpow_pos : 0 < T ^ (2 * s + 1) := Real.rpow_pos_of_pos hT_pos _
    have hdenom_pos : 0 < 2 * s + 1 := by linarith
    have hdiv_pos : 0 < T ^ (2 * s + 1) / (2 * s + 1) := div_pos hTpow_pos hdenom_pos
    have hdiv : ‖u 0‖ ^ 2 ≤
        2 * (2 * s + 1) * T ^ (-(2 * s + 1)) * Iu + (2 / (1 - 2 * s)) * T ^ (1 - 2 * s) * Iv := by
      have h1 : ‖u 0‖ ^ 2 ≤
          (2 * Iu) / (T ^ (2 * s + 1) / (2 * s + 1)) +
          (2 * (T ^ (1 - 2 * s) / (1 - 2 * s)) * Iv * (T ^ (2 * s + 1) / (2 * s + 1))) /
            (T ^ (2 * s + 1) / (2 * s + 1)) := by
        rw [← add_div]
        exact (le_div_iff₀ hdiv_pos).2 (by linarith)
      have h2 : (2 * Iu) / (T ^ (2 * s + 1) / (2 * s + 1)) =
          2 * (2 * s + 1) * T ^ (-(2 * s + 1)) * Iu := by
        rw [Real.rpow_neg hT_pos.le]
        field_simp [hTpow_pos.ne', hdenom_pos.ne']
      have h3 : (2 * (T ^ (1 - 2 * s) / (1 - 2 * s)) * Iv * (T ^ (2 * s + 1) / (2 * s + 1))) /
          (T ^ (2 * s + 1) / (2 * s + 1)) = (2 / (1 - 2 * s)) * T ^ (1 - 2 * s) * Iv := by
        rw [mul_div_cancel_right₀ _ hdiv_pos.ne']
        ring
      linarith
    have ha_pow_pos : 0 ≤ a ^ (1 - 2 * s) := Real.rpow_nonneg ha_pos.le _
    have hmul_a := mul_le_mul_of_nonneg_left hdiv ha_pow_pos
    have hT_inv1 : a ^ (1 - 2 * s) * T ^ (-(2 * s + 1)) = a ^ 2 := by
      dsimp only [T]
      rw [one_div, Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le, neg_neg,
        ← Real.rpow_add ha_pos]
      have : 1 - 2 * s + (2 * s + 1) = (2 : ℕ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have hT_inv2 : a ^ (1 - 2 * s) * T ^ (1 - 2 * s) = 1 := by
      dsimp only [T]
      rw [one_div, Real.inv_rpow ha_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha_pos _).ne']
    have hfinal : a ^ (1 - 2 * s) * ‖u 0‖ ^ 2 ≤
        2 * (1 + 2 * s) * (a ^ 2 * Iu) + (2 / (1 - 2 * s)) * Iv := by
      calc a ^ (1 - 2 * s) * ‖u 0‖ ^ 2
          ≤ a ^ (1 - 2 * s) * (2 * (2 * s + 1) * T ^ (-(2 * s + 1)) * Iu +
              (2 / (1 - 2 * s)) * T ^ (1 - 2 * s) * Iv) := hmul_a
        _ = 2 * (2 * s + 1) * (a ^ (1 - 2 * s) * T ^ (-(2 * s + 1))) * Iu +
              (2 / (1 - 2 * s)) * (a ^ (1 - 2 * s) * T ^ (1 - 2 * s)) * Iv := by ring
        _ = 2 * (1 + 2 * s) * (a ^ 2 * Iu) + (2 / (1 - 2 * s)) * Iv := by
              rw [hT_inv1, hT_inv2]; ring
    have hc1 : 2 * (1 + 2 * s) ≤ C1 := le_max_left _ _
    have hc2 : 2 / (1 - 2 * s) ≤ C1 := le_max_right _ _
    have hIu_a2 : 0 ≤ a ^ 2 * Iu := mul_nonneg (sq_nonneg a) hIu_nn
    nlinarith

private lemma lintegral_exp_rpow_bound {s a : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2)
    (ha : 1 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * a * t)) ≤
      ENNReal.ofReal ((2 ^ (-2 * s) / (2 * s + 1) + 2 ^ (2 - 2 * s)) * a ^ (-(2 * s + 1)) / 2) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  set T : ℝ := 1 / (2 * a)
  have hT_pos : 0 < T := div_pos one_pos (by linarith)
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) T ∪ Ioi T := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases hle : t ≤ T
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact lt_trans hT_pos ht
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge ht1.2 ht2
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  -- Part 1: Ioc 0 T
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * a * t)) ≤
      ENNReal.ofReal (T ^ (2 * s + 1) / (2 * s + 1)) := by
    have h1 : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * a * t)) ≤
        ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s)) := by
      refine setLIntegral_mono' measurableSet_Ioc (fun t ht => ?_)
      apply ENNReal.ofReal_le_ofReal
      have hexp : Real.exp (-2 * a * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) hexp
    have hpow_int : IntegrableOn (fun t : ℝ => t ^ (2 * s)) (Ioc 0 T) volume :=
      integrableOn_rpow_Ioc (by linarith) hT_pos.le
    have h2 : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (2 * s)) =
        ENNReal.ofReal (T ^ (2 * s + 1) / (2 * s + 1)) := by
      rw [← integral_rpow_Ioc (by linarith) hT_pos.le]
      exact (ofReal_integral_eq_lintegral_ofReal hpow_int
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht =>
          Real.rpow_nonneg ht.1.le _))).symm
    exact h1.trans_eq h2
  -- Part 2: Ioi T
  have hpart2 : ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * a * t)) ≤
      ENNReal.ofReal ((2 * a) ^ (-2 * s) * 2 / a) := by
    have hpt : ∀ t ∈ Ioi T,
        t ^ (2 * s) * Real.exp (-2 * a * t) ≤ (2 * a) ^ (-2 * s) * 2 * Real.exp (-a * t) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hT_pos ht
      have h2at : 1 ≤ 2 * a * t := by
        have h1 : 1 / (2 * a) < t := ht
        have h2a : 0 < 2 * a := by linarith
        exact le_of_lt ((div_lt_iff₀ h2a).1 h1 |> fun h => by linarith)
      have hpow : (2 * a * t) ^ (2 * s) ≤ 2 * a * t := by
        calc (2 * a * t) ^ (2 * s) ≤ (2 * a * t) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2at (by linarith)
          _ = 2 * a * t := Real.rpow_one _
      have hts : t ^ (2 * s) = (2 * a) ^ (-2 * s) * (2 * a * t) ^ (2 * s) := by
        rw [Real.mul_rpow (by linarith) ht_pos.le, ← mul_assoc,
          ← Real.rpow_add (by linarith)]
        have : -2 * s + 2 * s = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      have hexp_split : Real.exp (-2 * a * t) = Real.exp (-a * t) * Real.exp (-a * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hat_le : a * t * Real.exp (-a * t) ≤ 1 := by
        have h1 : a * t + 1 ≤ Real.exp (a * t) := by linarith [Real.add_one_le_exp (a * t)]
        have h2 : a * t ≤ Real.exp (a * t) := by linarith
        have h3 : -a * t = -(a * t) := by ring
        rw [h3, Real.exp_neg]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).2 (by linarith)
      have h1 : t ^ (2 * s) * Real.exp (-2 * a * t) ≤
          (2 * a) ^ (-2 * s) * (2 * a * t) * Real.exp (-2 * a * t) := by
        rw [hts, mul_assoc, mul_assoc (a := (2 * a) ^ (-2 * s))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * a) _)
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      calc t ^ (2 * s) * Real.exp (-2 * a * t)
          ≤ (2 * a) ^ (-2 * s) * (2 * a * t) * Real.exp (-2 * a * t) := h1
        _ = (2 * a) ^ (-2 * s) * 2 * (a * t * Real.exp (-a * t)) * Real.exp (-a * t) := by
            rw [hexp_split]; ring
        _ ≤ (2 * a) ^ (-2 * s) * 2 * 1 * Real.exp (-a * t) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine mul_le_mul_of_nonneg_left hat_le ?_
            positivity
        _ = (2 * a) ^ (-2 * s) * 2 * Real.exp (-a * t) := by ring
    have h1 : ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * a * t)) ≤
        ∫⁻ t in Ioi T, ENNReal.ofReal ((2 * a) ^ (-2 * s) * 2 * Real.exp (-a * t)) := by
      refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ENNReal.ofReal_le_ofReal (hpt t ht))
    have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi T) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) T)
    have hexp_val : ∫ t in Ioi T, Real.exp (-a * t) = Real.exp (-a * T) / a := by
      have hderiv : ∀ t ∈ Ici T,
          HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (Real.exp (-a * t)) t := by
        intro t _
        have h0 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        have h1 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (Real.exp (-a * t) * -a) t := h0.exp
        have h2 := (h1.neg).div_const a
        have heq : -(Real.exp (-a * t) * -a) / a = Real.exp (-a * t) := by
          field_simp [ha_pos.ne']
        rwa [heq] at h2
      have htend : Tendsto (fun x : ℝ => -Real.exp (-a * x) / a) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        have h2 : Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp h1
        have h3 := (h2.neg).div_const a
        simpa using h3
      have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hexp_int htend
      rw [hval]
      ring
    have h2 : ∫⁻ t in Ioi T, ENNReal.ofReal ((2 * a) ^ (-2 * s) * 2 * Real.exp (-a * t)) =
        ENNReal.ofReal ((2 * a) ^ (-2 * s) * 2 * (Real.exp (-a * T) / a)) := by
      have hci : IntegrableOn (fun t : ℝ => (2 * a) ^ (-2 * s) * 2 * Real.exp (-a * t))
          (Ioi T) volume := hexp_int.const_mul _
      rw [← hexp_val, ← integral_const_mul]
      exact (ofReal_integral_eq_lintegral_ofReal hci
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t _ => by positivity))).symm
    have h3 : (2 * a) ^ (-2 * s) * 2 * (Real.exp (-a * T) / a) ≤ (2 * a) ^ (-2 * s) * 2 / a := by
      have hexp1 : Real.exp (-a * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hpos : 0 ≤ (2 * a) ^ (-2 * s) * 2 := by positivity
      calc (2 * a) ^ (-2 * s) * 2 * (Real.exp (-a * T) / a)
          ≤ (2 * a) ^ (-2 * s) * 2 * (1 / a) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp1 ha_pos.le) hpos
        _ = (2 * a) ^ (-2 * s) * 2 / a := by ring
    exact h1.trans (h2.trans_le (ENNReal.ofReal_le_ofReal h3))
  have hsum := add_le_add hpart1 hpart2
  have hp1_nn : 0 ≤ T ^ (2 * s + 1) / (2 * s + 1) :=
    div_nonneg (Real.rpow_nonneg hT_pos.le _) (by linarith)
  have hp2_nn : 0 ≤ (2 * a) ^ (-2 * s) * 2 / a := by positivity
  rw [← ENNReal.ofReal_add hp1_nn hp2_nn] at hsum
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : T ^ (2 * s + 1) / (2 * s + 1) =
      2 ^ (-2 * s) / (2 * s + 1) * a ^ (-(2 * s + 1)) / 2 := by
    dsimp only [T]
    rw [one_div, Real.inv_rpow (by linarith), Real.mul_rpow (by norm_num) ha_pos.le,
      mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg ha_pos.le]
    have h2pow : (2 : ℝ) ^ (-(2 * s + 1)) = 2 ^ (-2 * s) / 2 := by
      have : -(2 * s + 1) = -2 * s - 1 := by ring
      rw [this, Real.rpow_sub (by norm_num), Real.rpow_one]
    rw [h2pow]; ring
  have h2 : (2 * a) ^ (-2 * s) * 2 / a =
      2 ^ (2 - 2 * s) * a ^ (-(2 * s + 1)) / 2 := by
    rw [Real.mul_rpow (by norm_num) ha_pos.le]
    have h2pow : (2 : ℝ) ^ (2 - 2 * s) = 2 ^ (-2 * s) * 4 := by
      have : 2 - 2 * s = -2 * s + 2 := by ring
      rw [this, Real.rpow_add (by norm_num)]
      norm_num
    have hapow : a ^ (-(2 * s + 1)) = a ^ (-2 * s) / a := by
      have : -(2 * s + 1) = -2 * s - 1 := by ring
      rw [this, Real.rpow_sub ha_pos, Real.rpow_one]
    rw [h2pow, hapow]; ring
  linarith

private lemma extension_ac {a : ℝ} (c : ℂ) (b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ((-a * Real.exp (-t * a) : ℝ) : ℂ) * c) volume 0 b ∧
      ((Real.exp (-b * a) : ℝ) : ℂ) * c =
        ((Real.exp (-(0 : ℝ) * a) : ℝ) : ℂ) * c +
          ∫ t in (0 : ℝ)..b, ((-a * Real.exp (-t * a) : ℝ) : ℂ) * c := by
  have hcont : Continuous (fun t : ℝ => ((-a * Real.exp (-t * a) : ℝ) : ℂ) * c) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const)))).mul
      continuous_const
  refine ⟨hcont.intervalIntegrable 0 b, ?_⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ => ((Real.exp (-x * a) : ℝ) : ℂ) * c)
        (((-a * Real.exp (-t * a) : ℝ) : ℂ) * c) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -x * a) (-a) t := by
      simpa using (hasDerivAt_id t).neg.mul_const a
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x * a)) (Real.exp (-t * a) * (-a)) t :=
      h1.exp
    have h3 : HasDerivAt (fun x : ℝ => ((Real.exp (-x * a) : ℝ) : ℂ))
        ((Real.exp (-t * a) * (-a) : ℝ) : ℂ) t :=
      h2.ofReal_comp
    have h4 := h3.mul_const c
    have heq : ((Real.exp (-t * a) * -a : ℝ) : ℂ) * c =
        ((-a * Real.exp (-t * a) : ℝ) : ℂ) * c := by
      congr 1; congr 1; ring
    rwa [heq] at h4
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 b)
  rw [hint]
  ring

end OMA_mo_222534_Helper

theorem OMA.solution : type_of% @OMA.S_mo_222534.main := by
  intro s hs1 hs2
  set C1 : ℝ := max (4 * (1 + 2 * s)) (4 / (1 - 2 * s))
  set C2 : ℝ := 2 ^ (-2 * s) / (2 * s + 1) + 2 ^ (2 - 2 * s)
  set C : ℝ := max C1 C2
  have hC1_pos : 0 < C1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC2_pos : 0 < C2 := by
    have h1 : 0 < (2 : ℝ) ^ (-2 * s) / (2 * s + 1) :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
    have h2 : 0 < (2 : ℝ) ^ (2 - 2 * s) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ μ _ lam hlam_meas hlam_nn
  constructor
  · -- Part 1: Trace bound
    intro U V hU_meas hV_meas hac
    unfold OMA.S_mo_222534.traceNormSq OMA.S_mo_222534.energyW
    -- Swap the integrals in energyW using Tonelli
    have hf_meas : Measurable (fun p : ℝ × Ω =>
        ENNReal.ofReal (p.1 ^ (2 * s) *
          ((1 + lam p.2 ^ 2) * ‖U p.1 p.2‖ ^ 2 + ‖V p.1 p.2‖ ^ 2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun p : ℝ × Ω => p.1 ^ (2 * s)) :=
        measurable_fst.pow_const (2 * s)
      have h2 : Measurable (fun p : ℝ × Ω => 1 + lam p.2 ^ 2) :=
        measurable_const.add ((hlam_meas.comp measurable_snd).pow_const 2)
      have h3 : Measurable (fun p : ℝ × Ω => ‖U p.1 p.2‖ ^ 2) :=
        hU_meas.norm.pow_const 2
      have h4 : Measurable (fun p : ℝ × Ω => ‖V p.1 p.2‖ ^ 2) :=
        hV_meas.norm.pow_const 2
      exact h1.mul ((h2.mul h3).add h4)
    rw [lintegral_lintegral_swap hf_meas.aemeasurable]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hac] with ω hω
    set a : ℝ := Real.sqrt (1 + lam ω ^ 2)
    have ha_ge : 1 ≤ a := by
      have : 1 ≤ 1 + lam ω ^ 2 := by nlinarith
      exact Real.one_le_sqrt.2 this
    have ha_sq : a ^ 2 = 1 + lam ω ^ 2 := Real.sq_sqrt (by positivity)
    have hlam_le_a : lam ω ≤ a := by
      have : lam ω ^ 2 ≤ 1 + lam ω ^ 2 := by linarith
      calc lam ω = Real.sqrt (lam ω ^ 2) := (Real.sqrt_sq (hlam_nn ω)).symm
        _ ≤ Real.sqrt (1 + lam ω ^ 2) := Real.sqrt_le_sqrt this
    have hcomp : 1 + lam ω ^ (1 - 2 * s) ≤ 2 * a ^ (1 - 2 * s) := by
      have h1 : (1 : ℝ) ≤ a ^ (1 - 2 * s) := Real.one_le_rpow ha_ge (by linarith)
      have h2 : lam ω ^ (1 - 2 * s) ≤ a ^ (1 - 2 * s) :=
        Real.rpow_le_rpow (hlam_nn ω) hlam_le_a (by linarith)
      linarith
    have hu_meas : Measurable (fun t : ℝ => U t ω) :=
      hU_meas.comp (measurable_id.prodMk measurable_const)
    have hv_meas : Measurable (fun t : ℝ => V t ω) :=
      hV_meas.comp (measurable_id.prodMk measurable_const)
    have hpt := OMA_mo_222534_Helper.pointwise_trace_bound hs1 hs2 ha_ge hu_meas hv_meas hω
    have hle1 : ENNReal.ofReal ((1 + lam ω ^ (1 - 2 * s)) * ‖U 0 ω‖ ^ 2) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (a ^ (1 - 2 * s) * ‖U 0 ω‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg ‖U 0 ω‖]
    have hC1_eq : 2 * max (2 * (1 + 2 * s)) (2 / (1 - 2 * s)) = C1 := by
      dsimp only [C1]
      rw [mul_max_of_nonneg _ _ (by norm_num)]
      ring_nf
    calc ENNReal.ofReal ((1 + lam ω ^ (1 - 2 * s)) * ‖U 0 ω‖ ^ 2)
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (a ^ (1 - 2 * s) * ‖U 0 ω‖ ^ 2) := hle1
      _ ≤ ENNReal.ofReal 2 *
            (ENNReal.ofReal (max (2 * (1 + 2 * s)) (2 / (1 - 2 * s))) *
              ∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (2 * s) * (a ^ 2 * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2))) := by
          gcongr
      _ = ENNReal.ofReal C1 *
            ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), hC1_eq, ha_sq]
      _ ≤ ENNReal.ofReal C *
            ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2)) := by
          gcongr
          exact le_max_left _ _
  · -- Part 2: Extension
    intro f hf_meas
    set a : Ω → ℝ := fun ω => Real.sqrt (1 + lam ω ^ 2)
    have ha_meas : Measurable a :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add (hlam_meas.pow_const 2))
    let U : ℝ → Ω → ℂ := fun t ω => ((Real.exp (-t * a ω) : ℝ) : ℂ) * f ω
    let V : ℝ → Ω → ℂ := fun t ω => ((-a ω * Real.exp (-t * a ω) : ℝ) : ℂ) * f ω
    have hU_meas : Measurable (Function.uncurry U) := by
      have h1 : Measurable (fun p : ℝ × Ω => Real.exp (-p.1 * a p.2)) :=
        Real.continuous_exp.measurable.comp
          ((measurable_fst.neg).mul (ha_meas.comp measurable_snd))
      exact (Complex.continuous_ofReal.measurable.comp h1).mul (hf_meas.comp measurable_snd)
    have hV_meas : Measurable (Function.uncurry V) := by
      have h1 : Measurable (fun p : ℝ × Ω => -a p.2 * Real.exp (-p.1 * a p.2)) :=
        ((ha_meas.comp measurable_snd).neg).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_fst.neg).mul (ha_meas.comp measurable_snd)))
      exact (Complex.continuous_ofReal.measurable.comp h1).mul (hf_meas.comp measurable_snd)
    have hAC : OMA.S_mo_222534.IsACWithDeriv μ U V := by
      refine Filter.Eventually.of_forall (fun ω b _ => ?_)
      exact OMA_mo_222534_Helper.extension_ac (f ω) b
    have hU0 : U 0 = f := by
      ext ω
      dsimp only [U]
      simp
    refine ⟨U, V, hU_meas, hV_meas, hAC, hU0, ?_⟩
    unfold OMA.S_mo_222534.energyW OMA.S_mo_222534.traceNormSq
    have hf_meas' : Measurable (fun p : ℝ × Ω =>
        ENNReal.ofReal (p.1 ^ (2 * s) *
          ((1 + lam p.2 ^ 2) * ‖U p.1 p.2‖ ^ 2 + ‖V p.1 p.2‖ ^ 2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun p : ℝ × Ω => p.1 ^ (2 * s)) :=
        measurable_fst.pow_const (2 * s)
      have h2 : Measurable (fun p : ℝ × Ω => 1 + lam p.2 ^ 2) :=
        measurable_const.add ((hlam_meas.comp measurable_snd).pow_const 2)
      have h3 : Measurable (fun p : ℝ × Ω => ‖U p.1 p.2‖ ^ 2) :=
        hU_meas.norm.pow_const 2
      have h4 : Measurable (fun p : ℝ × Ω => ‖V p.1 p.2‖ ^ 2) :=
        hV_meas.norm.pow_const 2
      exact h1.mul ((h2.mul h3).add h4)
    rw [lintegral_lintegral_swap hf_meas'.aemeasurable]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun ω => ?_)
    have ha_ge : 1 ≤ a ω := Real.one_le_sqrt.2 (by nlinarith)
    have ha_pos : 0 < a ω := lt_of_lt_of_le zero_lt_one ha_ge
    have ha_sq : a ω ^ 2 = 1 + lam ω ^ 2 := Real.sq_sqrt (by positivity)
    have hrew : ∀ t : ℝ,
        t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2) =
          (2 * a ω ^ 2 * ‖f ω‖ ^ 2) * (t ^ (2 * s) * Real.exp (-2 * a ω * t)) := by
      intro t
      dsimp only [U, V]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ha_pos,
        abs_of_pos (Real.exp_pos _), ← ha_sq]
      have hexp2 : Real.exp (-t * a ω) ^ 2 = Real.exp (-2 * a ω * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc t ^ (2 * s) * (a ω ^ 2 * (Real.exp (-t * a ω) * ‖f ω‖) ^ 2 +
            (a ω * Real.exp (-t * a ω) * ‖f ω‖) ^ 2)
          = t ^ (2 * s) * (2 * a ω ^ 2 * Real.exp (-t * a ω) ^ 2 * ‖f ω‖ ^ 2) := by ring
        _ = (2 * a ω ^ 2 * ‖f ω‖ ^ 2) * (t ^ (2 * s) * Real.exp (-2 * a ω * t)) := by
            rw [hexp2]; ring
    have hconst_nn : 0 ≤ 2 * a ω ^ 2 * ‖f ω‖ ^ 2 := by positivity
    have hstep1 :
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2)) =
        ENNReal.ofReal (2 * a ω ^ 2 * ‖f ω‖ ^ 2) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * a ω * t)) := by
      simp_rw [hrew, ENNReal.ofReal_mul hconst_nn]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hstep1]
    have hbd := OMA_mo_222534_Helper.lintegral_exp_rpow_bound hs1 hs2 ha_ge
    have hstep2 :
        ENNReal.ofReal (2 * a ω ^ 2 * ‖f ω‖ ^ 2) *
          ENNReal.ofReal (C2 * a ω ^ (-(2 * s + 1)) / 2) =
        ENNReal.ofReal (C2 * a ω ^ (1 - 2 * s) * ‖f ω‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul hconst_nn]
      congr 1
      have ha_pow : a ω ^ 2 * a ω ^ (-(2 * s + 1)) = a ω ^ (1 - 2 * s) := by
        rw [← Real.rpow_natCast (a ω) 2, ← Real.rpow_add ha_pos]
        congr 1; push_cast; ring
      calc 2 * a ω ^ 2 * ‖f ω‖ ^ 2 * (C2 * a ω ^ (-(2 * s + 1)) / 2)
          = C2 * (a ω ^ 2 * a ω ^ (-(2 * s + 1))) * ‖f ω‖ ^ 2 := by ring
        _ = C2 * a ω ^ (1 - 2 * s) * ‖f ω‖ ^ 2 := by rw [ha_pow]
    have ha_rpow_le : a ω ^ (1 - 2 * s) ≤ 1 + lam ω ^ (1 - 2 * s) := by
      have hp0 : 0 ≤ (1 - 2 * s) / 2 := by linarith
      have hp1 : (1 - 2 * s) / 2 ≤ 1 := by linarith
      have hsub := OMA_mo_222534_Helper.rpow_add_le_add_rpow zero_le_one (sq_nonneg (lam ω)) hp0 hp1
      have h1 : (1 : ℝ) ^ ((1 - 2 * s) / 2) = 1 := Real.one_rpow _
      have h2 : (lam ω ^ 2) ^ ((1 - 2 * s) / 2) = lam ω ^ (1 - 2 * s) := by
        rw [← Real.rpow_natCast (lam ω) 2, ← Real.rpow_mul (hlam_nn ω)]
        congr 1; push_cast; ring
      have h3 : a ω ^ (1 - 2 * s) = (1 + lam ω ^ 2) ^ ((1 - 2 * s) / 2) := by
        dsimp only [a]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h1, h2] at hsub
      rw [h3]
      exact hsub
    calc ENNReal.ofReal (2 * a ω ^ 2 * ‖f ω‖ ^ 2) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-2 * a ω * t))
        ≤ ENNReal.ofReal (2 * a ω ^ 2 * ‖f ω‖ ^ 2) *
            ENNReal.ofReal (C2 * a ω ^ (-(2 * s + 1)) / 2) := by gcongr
      _ = ENNReal.ofReal (C2 * a ω ^ (1 - 2 * s) * ‖f ω‖ ^ 2) := hstep2
      _ ≤ ENNReal.ofReal (C * ((1 + lam ω ^ (1 - 2 * s)) * ‖f ω‖ ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have hC2_le : C2 ≤ C := le_max_right _ _
          have h1 : C2 * a ω ^ (1 - 2 * s) ≤ C * (1 + lam ω ^ (1 - 2 * s)) :=
            mul_le_mul hC2_le ha_rpow_le (Real.rpow_nonneg ha_pos.le _) hC_pos.le
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f ω‖)
          linarith
      _ = ENNReal.ofReal C * ENNReal.ofReal ((1 + lam ω ^ (1 - 2 * s)) * ‖f ω‖ ^ 2) :=
          ENNReal.ofReal_mul hC_pos.le

