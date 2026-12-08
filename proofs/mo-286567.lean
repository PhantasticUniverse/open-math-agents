import OMAStatements.S_mo_286567

open MeasureTheory
open scoped ENNReal Pointwise

namespace MO286567

open OMA.S_mo_286567

private lemma measurePreserving_affineIsometryEquiv {n : ℕ}
    (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) :
    MeasurePreserving g (volume : Measure (Eucl n)) volume := by
  have hlin : MeasurePreserving g.linearIsometryEquiv volume volume :=
    g.linearIsometryEquiv.measurePreserving
  have hvadd : MeasurePreserving (fun x : Eucl n => g 0 + x) volume volume :=
    measurePreserving_add_left volume (g 0)
  have hcomp : (g : Eucl n → Eucl n) = (fun x => g 0 + x) ∘ g.linearIsometryEquiv := by
    funext x
    have := g.map_vadd 0 x
    simpa [vadd_eq_add, add_comm] using this
  rw [hcomp]
  exact hvadd.comp hlin

private lemma volume_image_affineIsometryEquiv {n : ℕ}
    (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (S : Set (Eucl n)) :
    volume (g '' S) = volume S := by
  have hmp := measurePreserving_affineIsometryEquiv g.symm
  have hpre : g.symm ⁻¹' S = g '' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro h; exact ⟨g.symm x, h, g.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [← hpre]
  exact hmp.measure_preimage_emb g.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding S

private lemma volume_sim_image {n : ℕ} (c : ℝ) (hc : 0 < c)
    (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (S : Set (Eucl n)) :
    volume (sim c O '' S) = ENNReal.ofReal (c ^ n) * volume S := by
  have h1 : sim c O '' S = c • (O '' S) := by
    ext y
    simp [sim, Set.mem_smul_set]
  rw [h1, Measure.addHaar_smul volume c (O '' S)]
  have hfin : Module.finrank ℝ (Eucl n) = n := finrank_euclideanSpace_fin
  rw [hfin, abs_of_pos (pow_pos hc n)]
  congr 1
  have hmp : MeasurePreserving O.symm volume volume := O.symm.measurePreserving
  have hpre : O.symm ⁻¹' S = O '' S := by
    ext x
    constructor
    · intro h; exact ⟨O.symm x, h, O.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [← hpre]
  exact hmp.measure_preimage_emb O.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding S

private lemma countable_of_isDiscrete {n : ℕ}
    {G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)} (hG : IsDiscrete G) :
    Countable G := by
  have hcov : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) =
      ⋃ k : ℕ, {g : Eucl n ≃ᵃⁱ[ℝ] Eucl n | g ∈ G ∧ dist (g 0) 0 ≤ (k : ℝ)} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hg
      obtain ⟨k, hk⟩ := exists_nat_ge (dist (g 0) 0)
      exact ⟨k, hg, hk⟩
    · rintro ⟨_, hg, _⟩; exact hg
  have hcount : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)).Countable := by
    rw [hcov]
    exact Set.countable_iUnion fun k => (hG 0 k).countable
  exact hcount.to_subtype

private lemma measure_eq_tsum_of_tiling {n : ℕ}
    (K : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) [Countable K]
    (W : Set (Eucl n)) (hW_conv : Convex ℝ W) (_hW_comp : IsCompact W)
    (hW_cov : (⋃ k ∈ K, k '' W) = Set.univ)
    (hW_disj : ∀ k ∈ K, k ≠ 1 → Disjoint (k '' interior W) (interior W))
    (E : Set (Eucl n)) (hE : MeasurableSet E) :
    volume E = ∑' k : K, volume (E ∩ k.1 '' W) := by
  have hfront0 : volume (frontier W) = 0 := hW_conv.addHaar_frontier (μ := volume)
  have hW_diff : ∀ k : K, volume (E ∩ k.1 '' W) = volume (E ∩ k.1 '' interior W) := by
    intro k
    apply le_antisymm
    · have hsub : E ∩ k.1 '' W ⊆ (E ∩ k.1 '' interior W) ∪ k.1 '' frontier W := by
        intro x ⟨hxE, hxW⟩
        rcases hxW with ⟨y, hyW, rfl⟩
        by_cases hyi : y ∈ interior W
        · exact Or.inl ⟨hxE, ⟨y, hyi, rfl⟩⟩
        · right
          refine ⟨y, ⟨subset_closure hyW, hyi⟩, rfl⟩
      calc volume (E ∩ k.1 '' W)
          ≤ volume ((E ∩ k.1 '' interior W) ∪ k.1 '' frontier W) := measure_mono hsub
        _ ≤ volume (E ∩ k.1 '' interior W) + volume (k.1 '' frontier W) := measure_union_le _ _
        _ = volume (E ∩ k.1 '' interior W) := by
            rw [volume_image_affineIsometryEquiv, hfront0, add_zero]
    · exact measure_mono (Set.inter_subset_inter_right E (Set.image_mono interior_subset))
  simp_rw [hW_diff]
  have hdisj_pair : Pairwise (Function.onFun Disjoint fun k : K => E ∩ k.1 '' interior W) := by
    intro k1 k2 hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hk_ne : k2.1⁻¹ * k1.1 ≠ 1 := by
      intro h1
      apply hne
      apply Subtype.ext
      have := congrArg (fun t => k2.1 * t) h1
      simpa [mul_assoc] using this
    have hmem : k2.1⁻¹ * k1.1 ∈ K := K.mul_mem (K.inv_mem k2.2) k1.2
    have hdj := hW_disj (k2.1⁻¹ * k1.1) hmem hk_ne
    rcases hx1.2 with ⟨y1, hy1, hxy1⟩
    rcases hx2.2 with ⟨y2, hy2, hxy2⟩
    refine Set.disjoint_left.mp hdj ?_ hy2
    refine ⟨y1, hy1, ?_⟩
    change k2.1.symm (k1.1 y1) = y2
    rw [hxy1, ← hxy2, k2.1.symm_apply_apply]
  have hmeas : ∀ k : K, MeasurableSet (E ∩ k.1 '' interior W) := fun k =>
    hE.inter ((k.1.toHomeomorph.isOpenMap _ isOpen_interior).measurableSet)
  rw [← measure_iUnion hdisj_pair hmeas]
  apply le_antisymm
  · have hsub : E ⊆ (⋃ k : K, E ∩ k.1 '' interior W) ∪ ⋃ k : K, k.1 '' frontier W := by
      intro x hxE
      have hx_univ : x ∈ (⋃ k ∈ K, k '' W) := by rw [hW_cov]; trivial
      simp only [Set.mem_iUnion, exists_prop] at hx_univ
      rcases hx_univ with ⟨k, hk, y, hyW, rfl⟩
      by_cases hyi : y ∈ interior W
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hxE, y, hyi, rfl⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, y, ⟨subset_closure hyW, hyi⟩, rfl⟩)
    have hnull : volume (⋃ k : K, k.1 '' frontier W) = 0 := by
      refine measure_iUnion_null fun k => ?_
      rw [volume_image_affineIsometryEquiv, hfront0]
    calc volume E
        ≤ volume ((⋃ k : K, E ∩ k.1 '' interior W) ∪ ⋃ k : K, k.1 '' frontier W) :=
          measure_mono hsub
      _ ≤ volume (⋃ k : K, E ∩ k.1 '' interior W) + volume (⋃ k : K, k.1 '' frontier W) :=
          measure_union_le _ _
      _ = volume (⋃ k : K, E ∩ k.1 '' interior W) := by rw [hnull, add_zero]
  · exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

private lemma ratio_ge_two {n : ℕ} (hn : 3 ≤ n) {r : ℝ≥0∞} (hr : r ∈ ratios n) :
    2 ≤ r := by
  rcases hr with ⟨G, U, c, O, hCryst, _hOrient, hFund, hc, hConj, rfl⟩
  have : Countable G := countable_of_isDiscrete hCryst.1
  rcases hFund with ⟨⟨S, hU_eq⟩, hInt_ne, hCov, hDisj⟩
  have hU_conv : Convex ℝ U := by rw [hU_eq]; exact convex_convexHull ℝ _
  have hU_comp : IsCompact U := by rw [hU_eq]; exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hU_meas : MeasurableSet U := hU_comp.isClosed.measurableSet
  have hU_pos : 0 < volume U :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hInt_ne) (measure_mono interior_subset)
  have hU_ne0 : volume U ≠ 0 := ne_of_gt hU_pos
  have hU_top : volume U ≠ ⊤ := hU_comp.measure_lt_top.ne
  have hc0 : 0 < c := by linarith
  let A : Eucl n ≃ₜ Eucl n :=
    (O.toHomeomorph).trans (Homeomorph.smulOfNeZero c (ne_of_gt hc0))
  have hA_eq : (A : Eucl n → Eucl n) = sim c O := rfl
  let V : Set (Eucl n) := sim c O '' U
  have hV_conv : Convex ℝ V := by
    have hlin : (sim c O : Eucl n → Eucl n) = (c • (O : Eucl n →ₗ[ℝ] Eucl n)) := rfl
    rw [show V = (c • (O : Eucl n →ₗ[ℝ] Eucl n)) '' U from rfl]
    exact hU_conv.linear_image _
  have hV_comp : IsCompact V := hU_comp.image A.continuous
  have hV_meas : MeasurableSet V := hV_comp.isClosed.measurableSet
  have hV_vol : volume V = ENNReal.ofReal (c ^ n) * volume U := volume_sim_image c hc0 O U
  have hcn_gt1 : 1 < c ^ n := one_lt_pow₀ hc (by omega)
  have hV_gt_U : volume U < volume V := by
    rw [hV_vol]
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (c ^ n) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hcn_gt1
    calc volume U = volume U * 1 := (mul_one _).symm
      _ < volume U * ENNReal.ofReal (c ^ n) :=
        ENNReal.mul_lt_mul_right hU_ne0 hU_top h1
      _ = ENNReal.ofReal (c ^ n) * volume U := mul_comm _ _
  let H : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n) :=
    { carrier := {h | h ∈ G ∧ ∃ g ∈ G, ∀ x, sim c O (g x) = h (sim c O x)}
      mul_mem' := by
        rintro h1 h2 ⟨hh1, g1, hg1, h1eq⟩ ⟨hh2, g2, hg2, h2eq⟩
        refine ⟨G.mul_mem hh1 hh2, g1 * g2, G.mul_mem hg1 hg2, fun x => ?_⟩
        change sim c O (g1 (g2 x)) = h1 (h2 (sim c O x))
        rw [h1eq (g2 x), h2eq x]
      one_mem' := ⟨G.one_mem, 1, G.one_mem, fun _ => rfl⟩
      inv_mem' := by
        rintro h ⟨hh, g, hg, heq⟩
        refine ⟨G.inv_mem hh, g⁻¹, G.inv_mem hg, fun x => ?_⟩
        apply h.injective
        change h (sim c O (g.symm x)) = h (h.symm (sim c O x))
        rw [h.apply_symm_apply, ← heq (g.symm x), g.apply_symm_apply] }
  have hHG : H ≤ G := fun _ hh => hh.1
  have : Countable H :=
    Function.Injective.countable (f := fun h : H => (⟨h.1, hHG h.2⟩ : G))
      fun h1 h2 h => Subtype.ext (congrArg (fun x : G => x.1) h)
  have hV_cov : (⋃ h ∈ H, h '' V) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    have hx : A.symm y ∈ ⋃ g ∈ G, g '' U := by rw [hCov]; trivial
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨g, hg, u, hu, hgu⟩
    obtain ⟨h, hhG, heq⟩ := hConj g hg
    refine ⟨h, ⟨hhG, g, hg, heq⟩, sim c O u, ⟨u, hu, rfl⟩, ?_⟩
    rw [← heq u, hgu]
    exact A.apply_symm_apply y
  have hV_disj : ∀ h ∈ H, h ≠ 1 → Disjoint (h '' interior V) (interior V) := by
    rintro h ⟨_, g, hg, heq⟩ hh_ne
    have hg_ne : g ≠ 1 := by
      intro hg1
      apply hh_ne
      apply AffineIsometryEquiv.ext
      intro x
      have hx := heq (A.symm x)
      rw [hg1] at hx
      change A (A.symm x) = h (A (A.symm x)) at hx
      rw [A.apply_symm_apply] at hx
      exact hx.symm
    have hintV : interior V = A '' interior U := by
      change interior (A '' U) = A '' interior U
      rw [A.image_interior]
    rw [hintV]
    refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    rcases hz1 with ⟨w, ⟨u1, hu1, rfl⟩, rfl⟩
    rcases hz2 with ⟨u2, hu2, hzu2⟩
    have hgu1 : A (g u1) = A u2 := by
      change sim c O (g u1) = sim c O u2
      rw [heq u1]
      exact hzu2.symm
    have hEq : g u1 = u2 := A.injective hgu1
    exact Set.disjoint_left.mp (hDisj g hg hg_ne) ⟨u1, hu1, hEq⟩ hu2
  have hcoset : ∀ r : G, ∑' h : H, volume (V ∩ (h.1 * r.1) '' U) = volume U := by
    intro r
    have hterm : ∀ h : H, volume (V ∩ (h.1 * r.1) '' U) = volume (r.1 '' U ∩ (h⁻¹).1 '' V) := by
      intro h
      have himg : (h⁻¹).1 '' (V ∩ (h.1 * r.1) '' U) = r.1 '' U ∩ (h⁻¹).1 '' V := by
        ext x
        simp only [Set.mem_image, Set.mem_inter_iff]
        constructor
        · rintro ⟨y, ⟨hyV, u, hu, hru⟩, hyx⟩
          refine ⟨⟨u, hu, ?_⟩, y, hyV, hyx⟩
          rw [← hyx, ← hru]
          exact (h.1.symm_apply_apply (r.1 u)).symm
        · rintro ⟨⟨u, hu, rfl⟩, y, hyV, hyx⟩
          refine ⟨y, ⟨hyV, u, hu, ?_⟩, hyx⟩
          change h.1 (r.1 u) = y
          rw [← hyx]
          exact h.1.apply_symm_apply y
      rw [← volume_image_affineIsometryEquiv (h⁻¹).1, himg]
    simp_rw [hterm]
    have hreindex : (∑' h : H, volume (r.1 '' U ∩ (h⁻¹).1 '' V)) =
        ∑' h : H, volume (r.1 '' U ∩ h.1 '' V) :=
      (Equiv.inv H).tsum_eq (fun h : H => volume (r.1 '' U ∩ h.1 '' V))
    rw [hreindex]
    have hmeas_rU : MeasurableSet (r.1 '' U) :=
      (hU_comp.image r.1.continuous).isClosed.measurableSet
    rw [← measure_eq_tsum_of_tiling H V hV_conv hV_comp hV_cov hV_disj (r.1 '' U) hmeas_rU]
    exact volume_image_affineIsometryEquiv r.1 U
  have hV_sum : volume V = ∑' g : G, volume (V ∩ g.1 '' U) :=
    measure_eq_tsum_of_tiling G U hU_conv hU_comp hCov hDisj V hV_meas
  have hV_ge : 2 * volume U ≤ volume V := by
    by_cases hall : ∀ g : G, g.1 ∈ H
    · exfalso
      let eHG : H ≃ G :=
        { toFun := fun h => ⟨h.1, hHG h.2⟩
          invFun := fun g => ⟨g.1, hall g⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hEq : volume V = volume U := by
        rw [hV_sum, ← eHG.tsum_eq]
        have h1 := hcoset 1
        simpa [eHG] using h1
      exact (ne_of_lt hV_gt_U) hEq.symm
    · push Not at hall
      obtain ⟨g0, hg0⟩ := hall
      let f : H ⊕ H → G := Sum.elim (fun h => ⟨h.1, hHG h.2⟩) (fun h => ⟨h.1 * g0.1, G.mul_mem (hHG h.2) g0.2⟩)
      have hf_inj : Function.Injective f := by
        rintro (h1 | h1) (h2 | h2) heq
        · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : G => x.1) heq))
        · exfalso
          have hv : h1.1 = h2.1 * g0.1 := congrArg (fun x : G => x.1) heq
          have hg0_eq : g0.1 = h2.1⁻¹ * h1.1 := by
            rw [hv, ← mul_assoc, inv_mul_cancel, one_mul]
          exact hg0 (hg0_eq ▸ H.mul_mem (H.inv_mem h2.2) h1.2)
        · exfalso
          have hv : h1.1 * g0.1 = h2.1 := congrArg (fun x : G => x.1) heq
          have hg0_eq : g0.1 = h1.1⁻¹ * h2.1 := by
            rw [← hv, ← mul_assoc, inv_mul_cancel, one_mul]
          exact hg0 (hg0_eq ▸ H.mul_mem (H.inv_mem h1.2) h2.2)
        · have hv : h1.1 * g0.1 = h2.1 * g0.1 := congrArg (fun x : G => x.1) heq
          exact congrArg Sum.inr (Subtype.ext (mul_right_cancel hv))
      have hle : (∑' x : H ⊕ H, volume (V ∩ (f x).1 '' U)) ≤ ∑' g : G, volume (V ∩ g.1 '' U) :=
        ENNReal.tsum_comp_le_tsum_of_injective hf_inj _
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable] at hle
      have hL : (∑' h : H, volume (V ∩ (f (Sum.inl h)).1 '' U)) = volume U := by
        have h1 := hcoset 1
        simpa [f] using h1
      have hR : (∑' h : H, volume (V ∩ (f (Sum.inr h)).1 '' U)) = volume U := by
        simpa [f] using hcoset g0
      rw [hL, hR, ← two_mul, ← hV_sum] at hle
      exact hle
  calc (2 : ℝ≥0∞) = (2 * volume U) / volume U :=
        (ENNReal.mul_div_cancel_right hU_ne0 hU_top).symm
    _ ≤ volume V / volume U := ENNReal.div_le_div_right hV_ge (volume U)

private lemma two_mem_ratios {n : ℕ} (hn : 3 ≤ n) : (2 : ℝ≥0∞) ∈ ratios n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hc_gt1 : 1 < c := by
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  have hc_pos : 0 < c := by linarith
  have hc_pow : c ^ n = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
  let sc : Fin n → ℝ := fun i => c ^ i.val
  have hsc_pos : ∀ i, 0 < sc i := fun i => pow_pos hc_pos i.val
  let latVec : (Fin n → ℤ) → Eucl n :=
    fun z => WithLp.toLp 2 (fun i => (z i : ℝ) * sc i)
  have hlat_zero : latVec 0 = 0 := by
    ext i; simp [latVec]
  have hlat_add : ∀ z w, latVec (z + w) = latVec z + latVec w := by
    intro z w; ext i; simp [latVec, add_mul]
  have hlat_neg : ∀ z, latVec (-z) = -latVec z := by
    intro z; ext i; simp [latVec]
  let tr : (Fin n → ℤ) → (Eucl n ≃ᵃⁱ[ℝ] Eucl n) :=
    fun z => AffineIsometryEquiv.constVAdd ℝ (Eucl n) (latVec z)
  have htr_apply : ∀ z x, tr z x = latVec z + x := fun _ _ => rfl
  let G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n) :=
    { carrier := Set.range tr
      mul_mem' := by
        rintro _ _ ⟨z1, rfl⟩ ⟨z2, rfl⟩
        refine ⟨z1 + z2, ?_⟩
        ext x i
        simp [htr_apply, hlat_add, add_assoc]
      one_mem' := ⟨0, by ext x i; simp [htr_apply, hlat_zero]⟩
      inv_mem' := by
        rintro _ ⟨z, rfl⟩
        refine ⟨-z, ?_⟩
        ext x i
        change (tr (-z) x) i = ((tr z).symm x) i
        have hsym : (tr z).symm x = -latVec z + x := by
          apply (tr z).injective
          rw [(tr z).apply_symm_apply, htr_apply, add_neg_cancel_left]
        rw [htr_apply, hlat_neg, hsym] }
  have hDisc : IsDiscrete G := by
    intro x R
    let bound : Fin n → ℤ := fun i => Int.ceil (|R| / sc i) + 1
    let box : Set (Fin n → ℤ) := Set.pi Set.univ fun i => Set.Icc (-bound i) (bound i)
    have hbox_fin : box.Finite := Set.Finite.pi fun i => Set.finite_Icc (-bound i) (bound i)
    refine (hbox_fin.image tr).subset ?_
    rintro _ ⟨⟨z, rfl⟩, hdist⟩
    refine ⟨z, ?_, rfl⟩
    intro i _
    have hnorm : ‖latVec z‖ ≤ R := by
      have h1 : dist (tr z x) x = ‖latVec z‖ := by
        rw [dist_eq_norm, htr_apply, add_sub_cancel_right]
      linarith
    have hi_le : |(z i : ℝ) * sc i| ≤ R := by
      have hpi : ‖(latVec z) i‖ ≤ ‖latVec z‖ := PiLp.norm_apply_le (latVec z) i
      simpa [latVec, Real.norm_eq_abs] using hpi.trans hnorm
    have hR_le : R ≤ |R| := le_abs_self R
    have habs : |(z i : ℝ)| ≤ |R| / sc i := by
      rw [abs_mul, abs_of_pos (hsc_pos i)] at hi_le
      exact (le_div_iff₀ (hsc_pos i)).mpr (hi_le.trans hR_le)
    have hceil : |R| / sc i ≤ (Int.ceil (|R| / sc i) : ℝ) := Int.le_ceil _
    have hle1 : (z i : ℝ) ≤ (bound i : ℝ) := by
      have : (z i : ℝ) ≤ |(z i : ℝ)| := le_abs_self _
      push_cast [bound]
      linarith
    have hge1 : -(bound i : ℝ) ≤ (z i : ℝ) := by
      have : -(z i : ℝ) ≤ |(z i : ℝ)| := neg_le_abs _
      push_cast [bound]
      linarith
    exact ⟨by exact_mod_cast hge1, by exact_mod_cast hle1⟩
  let U : Set (Eucl n) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ sc i}
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    constructor
    · exact add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1)
    · calc a * x i + b * y i ≤ a * sc i + b * sc i :=
            add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
              (mul_le_mul_of_nonneg_left (hy i).2 hb)
        _ = (a + b) * sc i := by ring
        _ = sc i := by rw [hab, one_mul]
  let corner : (Fin n → Bool) → Eucl n :=
    fun b => WithLp.toLp 2 (fun i => if b i then sc i else 0)
  have hU_poly : IsConvexPolytope U := by
    refine ⟨Finset.univ.image corner, ?_⟩
    apply le_antisymm
    · intro x hx
      let t : Fin n → ℝ := fun i => x i / sc i
      have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (hx i).1 (le_of_lt (hsc_pos i))
      have ht1 : ∀ i, t i ≤ 1 := fun i => (div_le_one (hsc_pos i)).mpr (hx i).2
      let w : (Fin n → Bool) → ℝ := fun b => ∏ i : Fin n, if b i then t i else 1 - t i
      have hw0 : ∀ b, 0 ≤ w b := fun b =>
        Finset.prod_nonneg fun i _ => by
          cases b i
          · simp; linarith [ht1 i]
          · simp; exact ht0 i
      have hprod_sum : ∀ (f : Fin n → Bool → ℝ),
          (∑ b : Fin n → Bool, ∏ i : Fin n, f i (b i)) =
          ∏ i : Fin n, (f i false + f i true) := by
        intro f
        rw [← Fintype.prod_sum]
        congr 1
        ext i
        rw [Fintype.sum_bool, add_comm]
      have hw_sum : ∑ b : Fin n → Bool, w b = 1 := by
        have := hprod_sum (fun i bit => if bit then t i else 1 - t i)
        simpa [w] using this
      have hx_eq : ∑ b : Fin n → Bool, w b • corner b = x := by
        ext j
        have hsum_j : (∑ b : Fin n → Bool, w b • corner b) j =
            ∑ b : Fin n → Bool, w b * (if b j then sc j else 0) := by
          simp [corner]
        rw [hsum_j]
        let g : Fin n → Bool → ℝ := fun i bit =>
          if i = j then (if bit then t j * sc j else 0)
          else (if bit then t i else 1 - t i)
        have hterm : ∀ b : Fin n → Bool,
            w b * (if b j then sc j else 0) = ∏ i : Fin n, g i (b i) := by
          intro b
          dsimp only [w]
          rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (b i)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => if b i then t i else 1 - t i)
              (Finset.mem_univ j)]
          have hrest : (∏ i ∈ Finset.univ.erase j, g i (b i)) =
              ∏ i ∈ Finset.univ.erase j, (if b i then t i else 1 - t i) :=
            Finset.prod_congr rfl fun i hi => by
              simp [g, (Finset.mem_erase.mp hi).1]
          rw [hrest]
          (cases hbj : b j <;> simp [g]); ring
        simp_rw [hterm, hprod_sum g]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest1 : (∏ i ∈ Finset.univ.erase j, (g i false + g i true)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            simp [g, (Finset.mem_erase.mp hi).1]
        rw [hrest1, mul_one]
        simp [g, t, div_mul_cancel₀ _ (ne_of_gt (hsc_pos j))]
      have hmem : Finset.univ.centerMass w corner ∈
          convexHull ℝ (corner '' ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool))) :=
        Finset.centerMass_mem_convexHull _ (fun b _ => hw0 b) (by rw [hw_sum]; norm_num)
          (fun b _ => Set.mem_image_of_mem corner (Finset.mem_univ b))
      have hcm : Finset.univ.centerMass w corner = x := by
        rw [Finset.centerMass, hw_sum, inv_one, one_smul, hx_eq]
      rw [← hcm]
      simpa [Finset.coe_image] using hmem
    · refine convexHull_min ?_ hU_conv
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨b, _, rfl⟩
      intro i
      cases hbi : b i <;> simp [corner, hbi, le_of_lt (hsc_pos i)]
  have hU_comp : IsCompact U := by
    rcases hU_poly with ⟨S, hS⟩
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hCov : (⋃ g ∈ G, g '' U) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    let z : Fin n → ℤ := fun i => ⌊x i / sc i⌋
    refine ⟨tr z, ⟨z, rfl⟩, x - latVec z, ?_, ?_⟩
    · intro i
      have h1 : (z i : ℝ) ≤ x i / sc i := Int.floor_le (x i / sc i)
      have h2 : x i / sc i < (z i : ℝ) + 1 := Int.lt_floor_add_one (x i / sc i)
      have h1' : (z i : ℝ) * sc i ≤ x i := (le_div_iff₀ (hsc_pos i)).mp h1
      have h2' : x i < ((z i : ℝ) + 1) * sc i := (div_lt_iff₀ (hsc_pos i)).mp h2
      change 0 ≤ x i - (z i : ℝ) * sc i ∧ x i - (z i : ℝ) * sc i ≤ sc i
      constructor <;> linarith
    · rw [htr_apply, add_sub_cancel]
  have hCocomp : IsCocompact G := by
    refine ⟨U, hU_comp, fun x => ?_⟩
    have hx : x ∈ ⋃ g ∈ G, g '' U := by rw [hCov]; trivial
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨g, hg, u, hu, hgu⟩
    refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
    have : g⁻¹ x = u := by
      rw [← hgu]; exact g.symm_apply_apply u
    rw [this]; exact hu
  have hOrient : IsOrientationPreserving G := by
    rintro _ ⟨z, rfl⟩
    have hlin : ((tr z).linear : Eucl n →ₗ[ℝ] Eucl n) = LinearMap.id := rfl
    rw [hlin, LinearMap.det_id]
    norm_num
  have hInt_ne : (interior U).Nonempty := by
    let Vopen : Set (Eucl n) := {x : Eucl n | ∀ i, 0 < x i ∧ x i < sc i}
    have hopen : IsOpen Vopen := by
      have : Vopen = ⋂ i : Fin n, (fun x : Eucl n => x i) ⁻¹' Set.Ioo 0 (sc i) := by
        ext x; simp [Vopen]
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
    have hsub : Vopen ⊆ U := fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    refine ⟨WithLp.toLp 2 (fun i => sc i / 2), interior_maximal hsub hopen ?_⟩
    intro i
    change 0 < sc i / 2 ∧ sc i / 2 < sc i
    constructor <;> linarith [hsc_pos i]
  have hInt_strict : ∀ x ∈ interior U, ∀ i, 0 < x i ∧ x i < sc i := by
    intro x hx i
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩
    let ei : Eucl n := PiLp.single 2 i (1 : ℝ)
    have hei_norm : ‖ei‖ = 1 := by
      simp [ei, PiLp.norm_single]
    have hminus : x - (ε / 2) • ei ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hei_norm,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hplus : x + (ε / 2) • ei ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hei_norm,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hm := (hminus i).1
    have hp := (hplus i).2
    simp [ei] at hm hp
    constructor <;> linarith
  have hDisj : ∀ g ∈ G, g ≠ 1 → Disjoint (g '' interior U) (interior U) := by
    rintro _ ⟨z, rfl⟩ hne
    have hz_ne : ∃ i, z i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext x i
      simp [htr_apply, latVec, hall i]
    rcases hz_ne with ⟨i, hi⟩
    refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
    rcases hy1 with ⟨x, hx, rfl⟩
    have hx_i := hInt_strict x hx i
    have hy_i := hInt_strict (tr z x) hy2 i
    change 0 < (z i : ℝ) * sc i + x i ∧ (z i : ℝ) * sc i + x i < sc i at hy_i
    rcases Int.lt_or_gt_of_ne hi with hlt | hgt
    · have hle : (z i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hsc_pos i]
    · have hge : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hgt
      nlinarith [hsc_pos i]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp
        by_cases h0 : i.val = 0
        · rw [h0]
          have h1 : 0 + n - 1 = n - 1 := by omega
          have h2 : n - 1 + 1 = n := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega : n - 1 < n), h2, Nat.mod_self]
        · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
          have h2 : i.val - 1 + 1 = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        apply Fin.ext
        dsimp
        by_cases hl : i.val + 1 = n
        · rw [hl, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]
          have h1 : i.val + 1 + n - 1 = i.val + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  let O : Eucl n ≃ₗᵢ[ℝ] Eucl n :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (σ i))
      invFun := fun x => WithLp.toLp 2 (fun i => x (σ.symm i))
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun r x => by ext i; rfl
      norm_map' := fun x => by
        change ‖WithLp.toLp 2 (fun i => x (σ i))‖ = ‖x‖
        have hsq : ‖WithLp.toLp 2 (fun i => x (σ i))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => x (σ i))), norm_nonneg x] }
  have hConj : ConjInto G c O := by
    rintro _ ⟨z, rfl⟩
    let z' : Fin n → ℤ := fun i =>
      if i.val = 0 then 2 * z (σ i) else z (σ i)
    refine ⟨tr z', ⟨z', rfl⟩, fun x => ?_⟩
    ext i
    change c * (latVec z (σ i) + x (σ i)) = (z' i : ℝ) * sc i + c * x (σ i)
    rw [mul_add]
    congr 1
    change c * ((z (σ i) : ℝ) * sc (σ i)) = (z' i : ℝ) * sc i
    by_cases hi0 : i.val = 0
    · have hσ : (σ i).val = n - 1 := by
        simp [σ, hi0, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      simp only [z', hi0, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, sc, hσ, pow_zero, mul_one]
      have hpow : c * c ^ (n - 1) = c ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      calc c * ((z (σ i) : ℝ) * c ^ (n - 1)) = (z (σ i) : ℝ) * (c * c ^ (n - 1)) := by ring
        _ = (z (σ i) : ℝ) * c ^ n := by rw [hpow]
        _ = 2 * (z (σ i) : ℝ) := by rw [hc_pow]; ring
    · have hσ : (σ i).val = i.val - 1 := by
        have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
        simp [σ, h1, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
      simp only [z', hi0, ↓reduceIte, sc, hσ]
      have hpow : c * c ^ (i.val - 1) = c ^ i.val := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
      calc c * ((z (σ i) : ℝ) * c ^ (i.val - 1)) = (z (σ i) : ℝ) * (c * c ^ (i.val - 1)) := by ring
        _ = (z (σ i) : ℝ) * c ^ i.val := by rw [hpow]
  have hU_pos : 0 < volume U :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hInt_ne) (measure_mono interior_subset)
  have hU_ne0 : volume U ≠ 0 := ne_of_gt hU_pos
  have hU_top : volume U ≠ ⊤ := hU_comp.measure_lt_top.ne
  refine ⟨G, U, c, O, ⟨hDisc, hCocomp⟩, hOrient, ⟨hU_poly, hInt_ne, hCov, hDisj⟩, hc_gt1, hConj, ?_⟩
  rw [volume_sim_image c hc_pos O U, hc_pow, ENNReal.ofReal_ofNat,
    ENNReal.mul_div_cancel_right hU_ne0 hU_top]

end MO286567

theorem OMA.solution : type_of% @OMA.S_mo_286567.main := by
  intro n hn
  exact ⟨MO286567.two_mem_ratios hn, fun _ hr => MO286567.ratio_ge_two hn hr⟩
