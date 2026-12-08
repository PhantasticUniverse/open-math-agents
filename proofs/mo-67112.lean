import OMAStatements.S_mo_67112

open scoped ComplexConjugate Matrix

namespace MO67112

/-- `SU(2)` realized as the unit sphere in `ℂ × ℂ` via `(a, b) ↦ [[a, -b̄], [b, ā]]`. -/
private abbrev SU2 := {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

private lemma su2_norm_sq_eq (p : SU2) :
    p.1.1 * conj p.1.1 + p.1.2 * conj p.1.2 = 1 := by
  have h := p.2
  have h1 : p.1.1 * conj p.1.1 = ((‖p.1.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : p.1.2 * conj p.1.2 = ((‖p.1.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, ← Complex.ofReal_add, h, Complex.ofReal_one]

private lemma su2_mul_mem (p q : SU2) :
    ‖p.1.1 * q.1.1 - conj p.1.2 * q.1.2‖ ^ 2 + ‖p.1.2 * q.1.1 + conj p.1.1 * q.1.2‖ ^ 2 = 1 := by
  have h :
      ((‖p.1.1 * q.1.1 - conj p.1.2 * q.1.2‖ ^ 2 +
        ‖p.1.2 * q.1.1 + conj p.1.1 * q.1.2‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← Complex.mul_conj]
    simp only [map_sub, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hp := su2_norm_sq_eq p
    have hq := su2_norm_sq_eq q
    calc (p.1.1 * q.1.1 - conj p.1.2 * q.1.2) * (conj p.1.1 * conj q.1.1 - p.1.2 * conj q.1.2) +
          (p.1.2 * q.1.1 + conj p.1.1 * q.1.2) * (conj p.1.2 * conj q.1.1 + p.1.1 * conj q.1.2)
        = (p.1.1 * conj p.1.1 + p.1.2 * conj p.1.2) *
          (q.1.1 * conj q.1.1 + q.1.2 * conj q.1.2) := by ring
      _ = 1 * 1 := by rw [hp, hq]
      _ = 1 := one_mul 1
  exact Complex.ofReal_injective (by simpa using h)

private instance : One SU2 := ⟨⟨(1, 0), by simp⟩⟩

private instance : Mul SU2 :=
  ⟨fun p q => ⟨(p.1.1 * q.1.1 - conj p.1.2 * q.1.2, p.1.2 * q.1.1 + conj p.1.1 * q.1.2),
    su2_mul_mem p q⟩⟩

private instance : Inv SU2 :=
  ⟨fun p => ⟨(conj p.1.1, -p.1.2), by simp [p.2]⟩⟩

private instance : Group SU2 where
  mul_assoc a b c := by
    apply Subtype.ext
    apply Prod.ext
    · change (a.1.1 * b.1.1 - conj a.1.2 * b.1.2) * c.1.1 -
          conj (a.1.2 * b.1.1 + conj a.1.1 * b.1.2) * c.1.2 =
        a.1.1 * (b.1.1 * c.1.1 - conj b.1.2 * c.1.2) -
          conj a.1.2 * (b.1.2 * c.1.1 + conj b.1.1 * c.1.2)
      simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    · change (a.1.2 * b.1.1 + conj a.1.1 * b.1.2) * c.1.1 +
          conj (a.1.1 * b.1.1 - conj a.1.2 * b.1.2) * c.1.2 =
        a.1.2 * (b.1.1 * c.1.1 - conj b.1.2 * c.1.2) +
          conj a.1.1 * (b.1.2 * c.1.1 + conj b.1.1 * c.1.2)
      simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
  one_mul a := by
    apply Subtype.ext
    apply Prod.ext
    · change 1 * a.1.1 - conj 0 * a.1.2 = a.1.1; simp
    · change 0 * a.1.1 + conj 1 * a.1.2 = a.1.2; simp
  mul_one a := by
    apply Subtype.ext
    apply Prod.ext
    · change a.1.1 * 1 - conj a.1.2 * 0 = a.1.1; simp
    · change a.1.2 * 1 + conj a.1.1 * 0 = a.1.2; simp
  inv_mul_cancel a := by
    apply Subtype.ext
    have ha := su2_norm_sq_eq a
    ext
    · change conj a.1.1 * a.1.1 - conj (-a.1.2) * a.1.2 = 1
      simp only [map_neg, neg_mul, sub_neg_eq_add]
      linear_combination ha
    · change -a.1.2 * a.1.1 + conj (conj a.1.1) * a.1.2 = 0
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring

private instance : IsTopologicalGroup SU2 where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).sub
        ((Complex.continuous_conj.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    · exact ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).add
        ((Complex.continuous_conj.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_conj.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).neg)

private noncomputable def su2HomeoSphere :
    SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun p :=
    ⟨WithLp.toLp 2 ![p.1.1.re, p.1.1.im, p.1.2.re, p.1.2.im], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2 ![p.1.1.re, p.1.1.im, p.1.2.re, p.1.2.im]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
          Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have h1 : ‖p.1.1‖ ^ 2 = p.1.1.re ^ 2 + p.1.1.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have h2 : ‖p.1.2‖ ^ 2 = p.1.2.re ^ 2 + p.1.2.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        linarith [p.2]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![p.1.1.re, p.1.1.im, p.1.2.re, p.1.2.im])]⟩
  invFun v :=
    ⟨(⟨v.1 0, v.1 1⟩, ⟨v.1 2, v.1 3⟩), by
      have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      have hsq : ‖v.1‖ ^ 2 = 1 := by rw [hv]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hsq
      have h1 : ‖(⟨v.1 0, v.1 1⟩ : ℂ)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : ‖(⟨v.1 2, v.1 3⟩ : ℂ)‖ ^ 2 = v.1 2 ^ 2 + v.1 3 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith⟩
  left_inv p := by
    apply Subtype.ext
    ext <;> rfl
  right_inv v := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
    · exact Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hcoord : ∀ i : Fin 4, Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => v.1 i) :=
      fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · have heq : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨v.1 0, v.1 1⟩ : ℂ)) =
          (fun v => (v.1 0 : ℂ) + (v.1 1 : ℂ) * Complex.I) := by
        funext v; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp (hcoord 0)).add
        ((Complex.continuous_ofReal.comp (hcoord 1)).mul continuous_const)
    · have heq : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨v.1 2, v.1 3⟩ : ℂ)) =
          (fun v => (v.1 2 : ℂ) + (v.1 3 : ℂ) * Complex.I) := by
        funext v; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp (hcoord 2)).add
        ((Complex.continuous_ofReal.comp (hcoord 3)).mul continuous_const)

private instance : CompactSpace SU2 :=
  su2HomeoSphere.symm.compactSpace

private instance : ConnectedSpace SU2 := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_sphere hrank 0 (by norm_num)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.mp hconn
  exact su2HomeoSphere.symm.surjective.connectedSpace su2HomeoSphere.symm.continuous

/-- `U(2)` as the subtype of `2 × 2` complex matrices `M` with `M * Mᴴ = 1`. -/
private abbrev U2 := {M : Matrix (Fin 2) (Fin 2) ℂ // M * Mᴴ = 1}

private lemma u2_conjTranspose_mul (M : U2) : M.1ᴴ * M.1 = 1 := by
  have hdet : IsUnit M.1.det := isUnit_iff_ne_zero.mpr fun h => by
    have h1 := congrArg Matrix.det M.2
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv : M.1⁻¹ = M.1ᴴ := by
    calc M.1⁻¹ = M.1⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M.1⁻¹ * (M.1 * M.1ᴴ) := by rw [M.2]
      _ = (M.1⁻¹ * M.1) * M.1ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M.1ᴴ := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = M.1ᴴ := Matrix.one_mul _
  rw [← hinv, Matrix.nonsing_inv_mul _ hdet]

private instance : One U2 := ⟨⟨1, by simp⟩⟩

private instance : Mul U2 :=
  ⟨fun A B => ⟨A.1 * B.1, by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.1, B.2,
      Matrix.one_mul, A.2]⟩⟩

private instance : Inv U2 :=
  ⟨fun A => ⟨A.1ᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact u2_conjTranspose_mul A⟩⟩

private instance : Group U2 where
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (u2_conjTranspose_mul a)

private instance : IsTopologicalGroup U2 where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact Complex.continuous_conj.comp
      ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))

private lemma u2_det_norm (M : U2) : ‖M.1.det‖ = 1 := by
  have h : M.1.det * conj M.1.det = 1 := by
    change M.1.det * star M.1.det = 1
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, M.2, Matrix.det_one]
  have hsq : ((‖M.1.det‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, h]
  have hr : ‖M.1.det‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsq)
  nlinarith [norm_nonneg M.1.det]

private lemma u2_entries_from_det (M : U2) :
    M.1 0 0 = M.1.det * conj (M.1 1 1) ∧ M.1 0 1 = -(M.1.det * conj (M.1 1 0)) := by
  have h00 := congrFun (congrFun M.2 0) 0
  have h01 := congrFun (congrFun M.2 0) 1
  have h10 := congrFun (congrFun M.2 1) 0
  have h11 := congrFun (congrFun M.2 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Complex.star_def] at h00 h01 h10 h11
  have hdet : M.1.det = M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 := Matrix.det_fin_two M.1
  constructor
  · calc M.1 0 0 = M.1 0 0 * (M.1 1 0 * conj (M.1 1 0) + M.1 1 1 * conj (M.1 1 1)) -
            (M.1 0 0 * conj (M.1 1 0) + M.1 0 1 * conj (M.1 1 1)) * M.1 1 0 := by
          rw [h11, h01]; ring
      _ = (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) * conj (M.1 1 1) := by ring
      _ = M.1.det * conj (M.1 1 1) := by rw [hdet]
  · calc M.1 0 1 = M.1 0 1 * (M.1 1 0 * conj (M.1 1 0) + M.1 1 1 * conj (M.1 1 1)) -
            (M.1 0 0 * conj (M.1 1 0) + M.1 0 1 * conj (M.1 1 1)) * M.1 1 1 := by
          rw [h11, h01]; ring
      _ = -((M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) * conj (M.1 1 0)) := by ring
      _ = -(M.1.det * conj (M.1 1 0)) := by rw [hdet]

private noncomputable def prodHomeoU2 : (SU2 × Circle) ≃ₜ U2 where
  toFun x :=
    ⟨!![x.2.1 * x.1.1.1, -(x.2.1 * conj x.1.1.2); x.1.1.2, conj x.1.1.1], by
      have hp := su2_norm_sq_eq x.1
      have hz : x.2.1 * conj x.2.1 = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      · calc x.2.1 * x.1.1.1 * (conj x.2.1 * conj x.1.1.1) +
              x.2.1 * conj x.1.1.2 * (conj x.2.1 * x.1.1.2)
            = (x.2.1 * conj x.2.1) * (x.1.1.1 * conj x.1.1.1 + x.1.1.2 * conj x.1.1.2) := by ring
          _ = 1 := by rw [hz, hp, mul_one]
      · ring
      · ring
      · linear_combination hp⟩
  invFun M :=
    (⟨(conj (M.1 1 1), M.1 1 0), by
      have h11 := congrFun (congrFun M.2 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Complex.star_def] at h11
      have hc : ((‖conj (M.1 1 1)‖ ^ 2 + ‖M.1 1 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.mul_conj, ← Complex.mul_conj]
        simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
        linear_combination h11
      exact Complex.ofReal_injective (by simpa using hc)⟩,
     ⟨M.1.det, mem_sphere_zero_iff_norm.mpr (u2_det_norm M)⟩)
  left_inv x := by
    have hp := su2_norm_sq_eq x.1
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext <;> simp
    · apply Subtype.ext
      change (!![x.2.1 * x.1.1.1, -(x.2.1 * conj x.1.1.2); x.1.1.2, conj x.1.1.1]).det = x.2.1
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      calc x.2.1 * x.1.1.1 * conj x.1.1.1 - -(x.2.1 * conj x.1.1.2) * x.1.1.2
          = x.2.1 * (x.1.1.1 * conj x.1.1.1 + x.1.1.2 * conj x.1.1.2) := by ring
        _ = x.2.1 := by rw [hp, mul_one]
  right_inv M := by
    apply Subtype.ext
    have ⟨h00, h01⟩ := u2_entries_from_det M
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have ha : Continuous (fun x : SU2 × Circle => x.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hb : Continuous (fun x : SU2 × Circle => x.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have hz : Continuous (fun x : SU2 × Circle => (x.2 : ℂ)) :=
      continuous_subtype_val.comp continuous_snd
    fin_cases i <;> fin_cases j
    · exact hz.mul ha
    · exact (hz.mul (Complex.continuous_conj.comp hb)).neg
    · exact hb
    · exact Complex.continuous_conj.comp ha
  continuous_invFun := by
    have hentry : ∀ i j : Fin 2, Continuous (fun M : U2 => M.1 i j) :=
      fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (Complex.continuous_conj.comp (hentry 1 1)).prodMk (hentry 1 0)
    · refine Continuous.subtype_mk ?_ _
      exact Continuous.matrix_det continuous_subtype_val

private instance : CompactSpace U2 :=
  prodHomeoU2.compactSpace

private instance : ConnectedSpace U2 :=
  prodHomeoU2.surjective.connectedSpace prodHomeoU2.continuous

private lemma u2_central_involution (x : U2)
    (hcent : ∀ g : U2, g * x = x * g) (hsq : x * x = 1) :
    x = 1 ∨ x = ⟨-1, by simp⟩ := by
  let A : U2 := ⟨!![1, 0; 0, -1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let B : U2 := ⟨!![0, 1; 1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hA := hcent A
  have hB := hcent B
  have hA01 := congrFun (congrFun (congrArg Subtype.val hA) 0) 1
  have hA10 := congrFun (congrFun (congrArg Subtype.val hA) 1) 0
  have hB01 := congrFun (congrFun (congrArg Subtype.val hB) 0) 1
  change (A.1 * x.1) 0 1 = (x.1 * A.1) 0 1 at hA01
  change (A.1 * x.1) 1 0 = (x.1 * A.1) 1 0 at hA10
  change (B.1 * x.1) 0 1 = (x.1 * B.1) 0 1 at hB01
  simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hA01 hA10 hB01
  have hx01 : x.1 0 1 = 0 := by
    have : x.1 0 1 + x.1 0 1 = 0 := by linear_combination hA01
    have h2 : (2 : ℂ) * x.1 0 1 = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hx10 : x.1 1 0 = 0 := by
    have : x.1 1 0 + x.1 1 0 = 0 := by linear_combination -hA10
    have h2 : (2 : ℂ) * x.1 1 0 = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hxdiag : x.1 1 1 = x.1 0 0 := by linear_combination hB01
  have hsq00 := congrFun (congrFun (congrArg Subtype.val hsq) 0) 0
  change (x.1 * x.1) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at hsq00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hx01, hx10,
    mul_zero, add_zero, Matrix.one_apply_eq] at hsq00
  have hfac : (x.1 0 0 - 1) * (x.1 0 0 + 1) = 0 := by linear_combination hsq00
  rcases mul_eq_zero.mp hfac with h1 | hm1
  · left
    have h00 : x.1 0 0 = 1 := sub_eq_zero.mp h1
    apply Subtype.ext
    change x.1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, hx01, hx10, hxdiag]
  · right
    have h00 : x.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hm1
    apply Subtype.ext
    change x.1 = -1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, hx01, hx10, hxdiag]

private lemma not_mulEquiv_u2_su2_prod_circle : ¬ Nonempty (U2 ≃* SU2 × Circle) := by
  rintro ⟨φ⟩
  let negSU2 : SU2 := ⟨(-1, 0), by simp⟩
  let negC : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let y1 : SU2 × Circle := (1, 1)
  let y2 : SU2 × Circle := (negSU2, 1)
  let y3 : SU2 × Circle := (1, negC)
  have hnegSU2_cent : ∀ p : SU2, p * negSU2 = negSU2 * p := fun p => by
    apply Subtype.ext
    apply Prod.ext
    · change p.1.1 * (-1) - conj p.1.2 * 0 = (-1) * p.1.1 - conj 0 * p.1.2; simp
    · change p.1.2 * (-1) + conj p.1.1 * 0 = 0 * p.1.1 + conj (-1) * p.1.2; simp
  have hnegSU2_sq : negSU2 * negSU2 = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · change (-1 : ℂ) * (-1) - conj 0 * 0 = 1; simp
    · change (0 : ℂ) * (-1) + conj (-1) * 0 = 0; simp
  have hnegC_sq : negC * negC = 1 := by
    apply Subtype.ext
    change (-1 : ℂ) * (-1) = 1
    norm_num
  have hinv_cent : ∀ y : SU2 × Circle, (∀ g, g * y = y * g) → y * y = 1 →
      φ.symm y = 1 ∨ φ.symm y = ⟨-1, by simp⟩ := by
    intro y hyc hysq
    refine u2_central_involution (φ.symm y) (fun g => ?_) ?_
    · apply φ.injective
      simp [hyc (φ g)]
    · rw [← map_mul, hysq, map_one]
  have h1 : φ.symm y1 = 1 ∨ φ.symm y1 = ⟨-1, by simp⟩ :=
    hinv_cent y1
      (fun g => Prod.ext (by change g.1 * 1 = 1 * g.1; simp) (by change g.2 * 1 = 1 * g.2; simp))
      (Prod.ext (one_mul 1) (one_mul 1))
  have h2 : φ.symm y2 = 1 ∨ φ.symm y2 = ⟨-1, by simp⟩ :=
    hinv_cent y2
      (fun g => Prod.ext (hnegSU2_cent g.1) (by change g.2 * 1 = 1 * g.2; simp))
      (Prod.ext hnegSU2_sq (one_mul 1))
  have h3 : φ.symm y3 = 1 ∨ φ.symm y3 = ⟨-1, by simp⟩ :=
    hinv_cent y3
      (fun g => Prod.ext (by change g.1 * 1 = 1 * g.1; simp) (mul_comm g.2 negC))
      (Prod.ext (one_mul 1) hnegC_sq)
  have h12 : y1 ≠ y2 := by
    intro h
    have := congrArg (fun p : SU2 × Circle => p.1.1.1) h
    change (1 : ℂ) = -1 at this
    norm_num at this
  have h13 : y1 ≠ y3 := by
    intro h
    have := congrArg (fun p : SU2 × Circle => (p.2 : ℂ)) h
    change (1 : ℂ) = -1 at this
    norm_num at this
  have h23 : y2 ≠ y3 := by
    intro h
    have := congrArg (fun p : SU2 × Circle => p.1.1.1) h
    change (-1 : ℂ) = 1 at this
    norm_num at this
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact h12 (φ.symm.injective (h1.trans h2.symm))
  · exact h12 (φ.symm.injective (h1.trans h2.symm))
  · exact h13 (φ.symm.injective (h1.trans h3.symm))
  · exact h23 (φ.symm.injective (h2.trans h3.symm))
  · exact h23 (φ.symm.injective (h2.trans h3.symm))
  · exact h13 (φ.symm.injective (h1.trans h3.symm))
  · exact h12 (φ.symm.injective (h1.trans h2.symm))
  · exact h12 (φ.symm.injective (h1.trans h2.symm))

end MO67112

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67112.main) := by
  intro hmain
  exact MO67112.not_mulEquiv_u2_su2_prod_circle
    (hmain MO67112.U2 (MO67112.SU2 × Circle) ⟨MO67112.prodHomeoU2.symm⟩)
