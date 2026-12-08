import OMAStatements.S_mo_224579
import Mathlib

open Set Filter Topology
open scoped ContDiff
open OMA.S_mo_224579

namespace MO224579

private def Y (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1, x 0, 0]

private def X (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (x 0 ^ 2 + x 1 ^ 2) • Y x

private def e1 : Fin 3 → ℝ := ![0, 1, 0]

private def north : Fin 3 → ℝ := ![0, 0, 1]

private lemma contDiff_Y : ContDiff ℝ ∞ Y := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (1 : Fin 3)).neg
  · exact contDiff_apply ℝ ℝ (0 : Fin 3)
  · exact contDiff_const

private lemma contDiff_X : ContDiff ℝ ∞ X := by
  have hrad : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => x 0 ^ 2 + x 1 ^ 2) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)
  exact hrad.smul contDiff_Y

private lemma tangent_Y : IsTangentToSphere Y := by
  intro x _
  simp only [dot3, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma tangent_X : IsTangentToSphere X := by
  intro x _
  simp only [dot3, X, Y, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma same_zeros : ∀ x ∈ sphere2, X x = 0 ↔ Y x = 0 := by
  intro x _
  constructor
  · intro hX
    have h0 : (x 0 ^ 2 + x 1 ^ 2) * (-x 1) = 0 := by
      have := congrFun hX 0
      simpa [X, Y] using this
    have h1 : (x 0 ^ 2 + x 1 ^ 2) * x 0 = 0 := by
      have := congrFun hX 1
      simpa [X, Y] using this
    have hxy : x 0 = 0 ∧ x 1 = 0 := by
      rcases mul_eq_zero.mp h1 with hsum | hx0
      · exact ⟨by nlinarith, by nlinarith⟩
      · rcases mul_eq_zero.mp h0 with hsum | hx1
        · exact ⟨hx0, by nlinarith⟩
        · exact ⟨hx0, by linarith⟩
    ext i
    fin_cases i <;> simp [Y, hxy.1, hxy.2]
  · intro hY
    simp [X, hY]

end MO224579

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224579.main) := by
  intro hmain
  obtain ⟨U, ψ, N, ⟨hU_open, hS_sub, hψ_smooth, hN_smooth, _, himm, _, _⟩, hshape⟩ :=
    hmain MO224579.X MO224579.Y MO224579.contDiff_X MO224579.contDiff_Y
      MO224579.tangent_X MO224579.tangent_Y MO224579.same_zeros
  let γ : ℝ → (Fin 3 → ℝ) := fun t => ![Real.sin t, 0, Real.cos t]
  have hγ_sphere : ∀ t : ℝ, γ t ∈ sphere2 := by
    intro t
    change dot3 (γ t) (γ t) = 1
    simp only [dot3, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Real.continuous_sin
    · exact continuous_const
    · exact Real.continuous_cos
  have hγ_zero : γ 0 = MO224579.north := by
    ext i
    fin_cases i <;> simp [γ, MO224579.north]
  have hnorth_mem : MO224579.north ∈ sphere2 := by
    rw [← hγ_zero]
    exact hγ_sphere 0
  have hnorth_U : MO224579.north ∈ U := hS_sub hnorth_mem
  have hψ_fderiv_cont : ContinuousAt (fun x => fderiv ℝ ψ x MO224579.e1) MO224579.north := by
    have hc : ContinuousOn (fderiv ℝ ψ) U :=
      hψ_smooth.continuousOn_fderiv_of_isOpen hU_open (WithTop.coe_le_coe.mpr le_top)
    have hca : ContinuousAt (fderiv ℝ ψ) MO224579.north :=
      hc.continuousAt (hU_open.mem_nhds hnorth_U)
    exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) MO224579.e1).continuous.continuousAt.comp hca
  have hN_fderiv_cont : ContinuousAt (fun x => fderiv ℝ N x MO224579.e1) MO224579.north := by
    have hc : ContinuousOn (fderiv ℝ N) U :=
      hN_smooth.continuousOn_fderiv_of_isOpen hU_open (WithTop.coe_le_coe.mpr le_top)
    have hca : ContinuousAt (fderiv ℝ N) MO224579.north :=
      hc.continuousAt (hU_open.mem_nhds hnorth_U)
    exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) MO224579.e1).continuous.continuousAt.comp hca
  have hrel : ∀ t : ℝ, 0 < t → t < 1 →
      (Real.sin t ^ 2) • fderiv ℝ N (γ t) MO224579.e1 = fderiv ℝ ψ (γ t) MO224579.e1 := by
    intro t ht0 ht1
    have hY_eq : MO224579.Y (γ t) = Real.sin t • MO224579.e1 := by
      ext i
      fin_cases i <;> simp [MO224579.Y, γ, MO224579.e1]
    have hX_eq : MO224579.X (γ t) = (Real.sin t ^ 3) • MO224579.e1 := by
      ext i
      (fin_cases i <;> simp [MO224579.X, MO224579.Y, γ, MO224579.e1]); ring
    have hs := hshape (γ t) (hγ_sphere t)
    rw [hX_eq, hY_eq, map_smul, map_smul] at hs
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
    have hsin_ne : Real.sin t ≠ 0 := ne_of_gt hsin_pos
    have hhs := congrArg (fun v : Fin 3 → ℝ => (Real.sin t)⁻¹ • v) hs
    simp only [smul_smul] at hhs
    have h1 : (Real.sin t)⁻¹ * Real.sin t ^ 3 = Real.sin t ^ 2 := by
      field_simp [hsin_ne]
    have h2 : (Real.sin t)⁻¹ * Real.sin t = 1 := inv_mul_cancel₀ hsin_ne
    rw [h1, h2, one_smul] at hhs
    exact hhs
  have hlim_rhs : Tendsto (fun t => fderiv ℝ ψ (γ t) MO224579.e1)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ ψ MO224579.north MO224579.e1)) := by
    have hγ_t : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 MO224579.north) := by
      rw [← hγ_zero]
      exact hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hψ_fderiv_cont.tendsto.comp hγ_t
  have hlim_lhs : Tendsto (fun t => (Real.sin t ^ 2) • fderiv ℝ N (γ t) MO224579.e1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hγ_t : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 MO224579.north) := by
      rw [← hγ_zero]
      exact hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hN_t : Tendsto (fun t => fderiv ℝ N (γ t) MO224579.e1)
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ N MO224579.north MO224579.e1)) :=
      hN_fderiv_cont.tendsto.comp hγ_t
    have hsin2 : Tendsto (fun t : ℝ => Real.sin t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => Real.sin t ^ 2) := Real.continuous_sin.pow 2
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ht
    simpa using hsin2.smul hN_t
  have hev : (fun t => (Real.sin t ^ 2) • fderiv ℝ N (γ t) MO224579.e1) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => fderiv ℝ ψ (γ t) MO224579.e1) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hrel t ht.1 ht.2
  have hlim_zero : Tendsto (fun t => fderiv ℝ ψ (γ t) MO224579.e1) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hlim_lhs.congr' hev
  have hfderiv_zero : fderiv ℝ ψ MO224579.north MO224579.e1 = 0 :=
    tendsto_nhds_unique hlim_rhs hlim_zero
  have hdot : dot3 MO224579.north MO224579.e1 = 0 := by
    simp [dot3, MO224579.north, MO224579.e1]
  have he1_zero : MO224579.e1 = 0 := himm MO224579.north hnorth_mem MO224579.e1 hdot hfderiv_zero
  have h10 : (1 : ℝ) = 0 := by
    have := congrFun he1_zero 1
    simp [MO224579.e1] at this
  norm_num at h10
