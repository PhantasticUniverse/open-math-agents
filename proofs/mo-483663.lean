import OMAStatements.S_mo_483663
import Mathlib

namespace OMA483663Disproof

open OMA.S_mo_483663

private abbrev H := Quaternion ℝ

private noncomputable def qTerm {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → H)
    (p q : Fin 3) (u v : H) : H :=
  ∑ t : Fin n, if i t = p ∧ j t = q then a t * u * b t * v * c t else 0

private lemma qTerm_smul_left {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → H)
    (p q : Fin 3) (r : ℝ) (u v : H) :
    qTerm i j a b c p q ((r : H) * u) v = (r : H) * qTerm i j a b c p q u v := by
  simp only [qTerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · have hr : ∀ z : H, z * (r : H) = (r : H) * z := fun z =>
      (Quaternion.coe_commutes r z).symm
    calc a t * ((r : H) * u) * b t * v * c t
        = (a t * (r : H)) * u * b t * v * c t := by simp [mul_assoc]
      _ = ((r : H) * a t) * u * b t * v * c t := by rw [hr]
      _ = (r : H) * (a t * u * b t * v * c t) := by simp [mul_assoc]
  · simp

private lemma qTerm_smul_right {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → H)
    (p q : Fin 3) (r : ℝ) (u v : H) :
    qTerm i j a b c p q u ((r : H) * v) = (r : H) * qTerm i j a b c p q u v := by
  simp only [qTerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · have hr : ∀ z : H, z * (r : H) = (r : H) * z := fun z =>
      (Quaternion.coe_commutes r z).symm
    calc a t * u * b t * ((r : H) * v) * c t
        = (a t * u * b t * (r : H)) * v * c t := by simp [mul_assoc]
      _ = ((r : H) * (a t * u * b t)) * v * c t := by rw [hr]
      _ = (r : H) * (a t * u * b t * v * c t) := by simp [mul_assoc]
  · simp

private lemma quadraticValue_decomp {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → H)
    (x : Fin 3 → H) :
    quadraticValue i j a b c x =
      qTerm i j a b c 0 0 (x 0) (x 0) +
      (qTerm i j a b c 0 1 (x 0) (x 1) + qTerm i j a b c 1 0 (x 1) (x 0)) +
      (qTerm i j a b c 1 1 (x 1) (x 1) +
        qTerm i j a b c 0 2 (x 0) (x 2) + qTerm i j a b c 2 0 (x 2) (x 0)) +
      (qTerm i j a b c 1 2 (x 1) (x 2) + qTerm i j a b c 2 1 (x 2) (x 1)) +
      qTerm i j a b c 2 2 (x 2) (x 2) := by
  simp only [quadraticValue, qTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize i t = p
  generalize j t = q
  fin_cases p <;> fin_cases q <;> simp

private lemma laurent_zero_coeffs {c4 c3 c2 c1 c0 : H}
    (h : ∀ r : ℝ, r ≠ 0 →
      (((r ^ 2 : ℝ) : H)) * c4 + (r : H) * c3 + c2 +
        (((r⁻¹ : ℝ) : H)) * c1 + ((((r ^ 2)⁻¹ : ℝ) : H)) * c0 = 0) :
    c4 = 0 ∧ c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have hev : ∀ (r : ℝ), r ≠ 0 →
      (((r ^ 4 : ℝ) : H)) * c4 + (((r ^ 3 : ℝ) : H)) * c3 +
        (((r ^ 2 : ℝ) : H)) * c2 + (r : H) * c1 + c0 = 0 := by
    intro r hr
    have h0 := congrArg (fun z : H => (((r ^ 2 : ℝ) : H)) * z) (h r hr)
    simp only [mul_zero, mul_add, ← mul_assoc, ← Quaternion.coe_mul] at h0
    have hp4 : r ^ 2 * r ^ 2 = r ^ 4 := by ring
    have hp3 : r ^ 2 * r = r ^ 3 := by ring
    have hp1 : r ^ 2 * r⁻¹ = r := by field_simp [hr]
    have hp0 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr)
    rw [hp4, hp3, hp1, hp0, Quaternion.coe_one, one_mul] at h0
    exact h0
  have hcomp : ∀ f : H → ℝ,
      (f 0 = 0) →
      (∀ x y : H, f (x + y) = f x + f y) →
      (∀ (r : ℝ) (x : H), f ((r : H) * x) = r * f x) →
      f c4 = 0 ∧ f c3 = 0 ∧ f c2 = 0 ∧ f c1 = 0 ∧ f c0 = 0 := by
    intro f hf0 hfadd hfmul
    have eval_eq : ∀ (r : ℝ), r ≠ 0 →
        r ^ 4 * f c4 + r ^ 3 * f c3 + r ^ 2 * f c2 + r * f c1 + f c0 = 0 := by
      intro r hr
      have := congrArg f (hev r hr)
      rw [hf0] at this
      simp only [hfadd, hfmul] at this
      exact this
    have r1 := eval_eq 1 (by norm_num)
    have rm1 := eval_eq (-1) (by norm_num)
    have r2 := eval_eq 2 (by norm_num)
    have rm2 := eval_eq (-2) (by norm_num)
    have r3 := eval_eq 3 (by norm_num)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hre := hcomp QuaternionAlgebra.re rfl (fun _ _ => rfl) (fun _ _ => by simp)
  have himI := hcomp QuaternionAlgebra.imI rfl (fun _ _ => rfl) (fun _ _ => by simp)
  have himJ := hcomp QuaternionAlgebra.imJ rfl (fun _ _ => rfl) (fun _ _ => by simp)
  have himK := hcomp QuaternionAlgebra.imK rfl (fun _ _ => rfl) (fun _ _ => by simp)
  refine ⟨QuaternionAlgebra.ext hre.1 himI.1 himJ.1 himK.1,
    QuaternionAlgebra.ext hre.2.1 himI.2.1 himJ.2.1 himK.2.1,
    QuaternionAlgebra.ext hre.2.2.1 himI.2.2.1 himJ.2.2.1 himK.2.2.1,
    QuaternionAlgebra.ext hre.2.2.2.1 himI.2.2.2.1 himJ.2.2.2.1 himK.2.2.2.1,
    QuaternionAlgebra.ext hre.2.2.2.2 himI.2.2.2.2 himJ.2.2.2.2 himK.2.2.2.2⟩

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_483663.main) := by
  intro hmain
  obtain ⟨n, i, j, a, b, c, hQ⟩ := hmain H
  have hvanish : ∀ (u v : H), u ≠ 0 → v ≠ 0 →
      let w := v * u⁻¹ * v
      qTerm i j a b c 0 0 u u = 0 ∧
      (qTerm i j a b c 0 1 u v + qTerm i j a b c 1 0 v u = 0) ∧
      (qTerm i j a b c 1 1 v v + qTerm i j a b c 0 2 u w + qTerm i j a b c 2 0 w u = 0) ∧
      (qTerm i j a b c 1 2 v w + qTerm i j a b c 2 1 w v = 0) ∧
      qTerm i j a b c 2 2 w w = 0 := by
    intro u v hu hv
    dsimp only
    set w := v * u⁻¹ * v
    refine laurent_zero_coeffs (fun r hr => ?_)
    let x : Fin 3 → H := ![((r : H) * u), v, (((r⁻¹ : ℝ) : H) * w)]
    have hx_eq : x 1 = x 0 * (x 1)⁻¹ * x 2 := by
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcomm : ∀ z : H, z * ((r⁻¹ : ℝ) : H) = ((r⁻¹ : ℝ) : H) * z := fun z =>
        (Quaternion.coe_commutes r⁻¹ z).symm
      have hrr : (r : H) * ((r⁻¹ : ℝ) : H) = 1 := by
        rw [← Quaternion.coe_mul, mul_inv_cancel₀ hr, Quaternion.coe_one]
      calc v = 1 * v := (one_mul v).symm
        _ = (r : H) * ((r⁻¹ : ℝ) : H) * (u * (v⁻¹ * v) * u⁻¹ * v) := by
            rw [hrr, inv_mul_cancel₀ hv, mul_one, mul_inv_cancel₀ hu, one_mul, one_mul]
        _ = (r : H) * (((r⁻¹ : ℝ) : H) * (u * v⁻¹)) * (v * u⁻¹ * v) := by simp [mul_assoc]
        _ = (r : H) * ((u * v⁻¹) * ((r⁻¹ : ℝ) : H)) * (v * u⁻¹ * v) := by rw [← hcomm]
        _ = (r : H) * u * v⁻¹ * (((r⁻¹ : ℝ) : H) * (v * u⁻¹ * v)) := by simp [mul_assoc]
    have hzero : quadraticValue i j a b c x = 0 := (hQ x hv).mpr hx_eq
    rw [quadraticValue_decomp] at hzero
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hzero
    have hr2 : (r : H) * ((r : H) * qTerm i j a b c 0 0 u u) =
        (((r ^ 2 : ℝ) : H)) * qTerm i j a b c 0 0 u u := by
      rw [← mul_assoc, ← Quaternion.coe_mul, ← sq]
    have hrinv2 : (((r⁻¹ : ℝ) : H)) * ((((r⁻¹ : ℝ) : H)) * qTerm i j a b c 2 2 w w) =
        ((((r ^ 2)⁻¹ : ℝ) : H)) * qTerm i j a b c 2 2 w w := by
      rw [← mul_assoc, ← Quaternion.coe_mul, show r⁻¹ * r⁻¹ = (r ^ 2)⁻¹ by field_simp [hr]]
    have hrmul : (r : H) * ((((r⁻¹ : ℝ) : H)) * qTerm i j a b c 0 2 u w) =
        qTerm i j a b c 0 2 u w := by
      rw [← mul_assoc, ← Quaternion.coe_mul, mul_inv_cancel₀ hr, Quaternion.coe_one, one_mul]
    have hrmul' : (((r⁻¹ : ℝ) : H)) * ((r : H) * qTerm i j a b c 2 0 w u) =
        qTerm i j a b c 2 0 w u := by
      rw [← mul_assoc, ← Quaternion.coe_mul, inv_mul_cancel₀ hr, Quaternion.coe_one, one_mul]
    rw [qTerm_smul_left, qTerm_smul_right, hr2,
      qTerm_smul_left, qTerm_smul_right,
      qTerm_smul_left, qTerm_smul_right, hrmul,
      qTerm_smul_left, qTerm_smul_right, hrmul',
      qTerm_smul_right, qTerm_smul_left,
      qTerm_smul_left, qTerm_smul_right, hrinv2] at hzero
    rw [← mul_add, ← mul_add] at hzero
    exact hzero
  let qi : H := ⟨0, 1, 0, 0⟩
  let qj : H := ⟨0, 0, 1, 0⟩
  have h1_ne : (1 : H) ≠ 0 := one_ne_zero
  have hqi_ne : qi ≠ 0 := by
    intro h
    have h0 : qi.imI = (0 : H).imI := congrArg QuaternionAlgebra.imI h
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hqj_ne : qj ≠ 0 := by
    intro h
    have h0 : qj.imJ = (0 : H).imJ := congrArg QuaternionAlgebra.imJ h
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hqi_inv : qi⁻¹ = -qi := by
    apply inv_eq_of_mul_eq_one_right
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (norm_num; rfl)
  have hqj_inv : qj⁻¹ = -qj := by
    apply inv_eq_of_mul_eq_one_right
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (norm_num; rfl)
  have hw_j : qj * qi⁻¹ * qj = -qi := by
    rw [hqi_inv]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> norm_num
  have hv_i1 := (hvanish qi 1 hqi_ne h1_ne).2.2.1
  have hv_ij := (hvanish qi qj hqi_ne hqj_ne).2.2.1
  have hv_11 := (hvanish 1 1 h1_ne h1_ne).2.2.1
  have hv_1j := hvanish 1 qj h1_ne hqj_ne
  simp only [one_mul, mul_one, hqi_inv] at hv_i1
  rw [hw_j] at hv_ij
  simp only [one_mul, inv_one] at hv_11
  have hq11_eq : qTerm i j a b c 1 1 qj qj = qTerm i j a b c 1 1 1 1 := by
    have hsub := congrArg
      (fun z : H => z - (qTerm i j a b c 0 2 qi (-qi) + qTerm i j a b c 2 0 (-qi) qi))
      (hv_ij.trans hv_i1.symm)
    simpa [add_assoc] using hsub
  have hQ_1j1 : quadraticValue i j a b c ![1, qj, 1] = 0 := by
    rw [quadraticValue_decomp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h00 : qTerm i j a b c 0 0 1 1 = 0 := hv_1j.1
    have h01 : qTerm i j a b c 0 1 1 qj + qTerm i j a b c 1 0 qj 1 = 0 := hv_1j.2.1
    have h22 : qTerm i j a b c 2 2 1 1 = 0 := by
      have := (hvanish 1 1 h1_ne h1_ne).2.2.2.2
      simpa using this
    have h12 : qTerm i j a b c 1 2 qj 1 + qTerm i j a b c 2 1 1 qj = 0 := by
      have h := hv_1j.2.2.2.1
      have hsq : qj * (1 : H)⁻¹ * qj = -1 := by
        rw [inv_one, mul_one]
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (norm_num; rfl)
      rw [hsq] at h
      have hneg := qTerm_smul_right i j a b c 1 2 (-1) qj 1
      have hneg' := qTerm_smul_left i j a b c 2 1 (-1) 1 qj
      simp only [Quaternion.coe_neg, Quaternion.coe_one, neg_mul, one_mul] at hneg hneg'
      rw [hneg, hneg'] at h
      have h2 := congrArg Neg.neg h
      simpa [neg_add, neg_neg, add_comm] using h2
    rw [h00, h01, hq11_eq, hv_11, h12, h22]
    simp
  have heq := (hQ ![1, qj, 1] hqj_ne).mp hQ_1j1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one,
    hqj_inv] at heq
  have h0 : qj.imJ = (-qj).imJ := congrArg QuaternionAlgebra.imJ heq
  change (1 : ℝ) = -1 at h0
  norm_num at h0

end OMA483663Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483663.main) :=
  OMA483663Disproof.disproof_main
