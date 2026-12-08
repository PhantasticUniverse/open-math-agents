import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2
import Mathlib

namespace E27BasePeriods

open scoped NumberField Polynomial
open WeierstrassCurve IsDedekindDomain IsLocalRing

/-- The base congruent-number elliptic curve `E₁ : y^2 = x^3 - x` over `ℚ`. -/
noncomputable def E1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, 0⟩

/-! ### Part 1: Euler product & local power series of `E₁` -/

noncomputable def residueFieldEquivZMod (v : HeightOneSpectrum (𝓞 ℚ)) :
    ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let e : v.adicCompletionIntegers ℚ ≃+* ℤ_[Rat.HeightOneSpectrum.primesEquiv v] :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hIJ : IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v] =
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)).map e.toRingHom :=
    (IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)).symm
  exact (Ideal.quotientEquiv _ _ e hIJ).trans PadicInt.residueField

theorem residueCard (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr (residueFieldEquivZMod v).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem isMultiplicative_LFunction (E : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative E.LFunction := by
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
  have hpow : IsPrimePow (Nat.card (ResidueField (v.adicCompletionIntegers ℚ))) := by
    rw [residueCard v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow
  have hcc : PowerSeries.constantCoeff
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) = 1 := by
    rw [WeierstrassCurve.localPowerSeries]
    simp
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpow _ hcc

private theorem northcott_residueCard :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun B => ?_⟩
  have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
      Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) ≤ B} ⊆
      (fun v : HeightOneSpectrum (𝓞 ℚ) => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
        Set.Iic B := by
    intro v hv
    simpa [residueCard v] using hv
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage ?_ (Set.finite_Iic B)
  intro x _ y _ hxy
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hxy)

private theorem primesEquiv_symm_val (p : ℕ) (hp : p.Prime) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
  intro v
  have h : Rat.HeightOneSpectrum.primesEquiv v = (⟨p, hp⟩ : Nat.Primes) :=
    Equiv.apply_symm_apply Rat.HeightOneSpectrum.primesEquiv (⟨p, hp⟩ : Nat.Primes)
  exact congrArg Subtype.val h

theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    E.LFunction (p ^ k) =
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)).coeff k := by
  intro v
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun w => Nat.card (ResidueField (w.adicCompletionIntegers ℚ))
  let f : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun w => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_residueCard
  have hcc : ∀ w, (f w).constantCoeff = 1 := fun w => by
    simp [f, WeierstrassCurve.localPowerSeries]
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hcc (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v s₀
  have hprod : (∏ w ∈ s, ArithmeticFunction.ofPowerSeries (q w) (f w)) (p ^ k) =
      E.LFunction (p ^ k) :=
    hs₀ s (Finset.subset_insert v s₀)
  rw [← hprod]
  have hmem : v ∈ s := Finset.mem_insert_self v s₀
  rw [← Finset.mul_prod_erase s _ hmem, ArithmeticFunction.mul_apply]
  have hqv : q v = p := by
    dsimp only [q, v]
    rw [residueCard, primesEquiv_symm_val]
  have herase : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v ∉ t →
      ∀ j : ℕ, (∏ w ∈ t, ArithmeticFunction.ofPowerSeries (q w) (f w)) (p ^ j) =
        if j = 0 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro j
      simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj, hp.ne_one]
    | insert w t hwt ih =>
      intro j
      have hwv : w ≠ v := fun h => ht (h ▸ Finset.mem_insert_self w t)
      have hvt : v ∉ t := fun h => ht (Finset.mem_insert_of_mem h)
      have hqw_ne : q w ≠ p := by
        intro h
        apply hwv
        have : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
          rw [← residueCard w, ← residueCard v]
          exact h.trans hqv.symm
        exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext this)
      have hqw_prime : (q w).Prime := by
        rw [show q w = (Rat.HeightOneSpectrum.primesEquiv w : ℕ) from residueCard w]
        exact (Rat.HeightOneSpectrum.primesEquiv w).2
      rw [Finset.prod_insert hwt, ArithmeticFunction.mul_apply]
      have hterm : ∀ x ∈ (p ^ j).divisorsAntidiagonal,
          ArithmeticFunction.ofPowerSeries (q w) (f w) x.1 *
            (∏ u ∈ t, ArithmeticFunction.ofPowerSeries (q u) (f u)) x.2 =
          if x = (1, p ^ j) then (if j = 0 then 1 else 0) else 0 := by
        rintro ⟨a, b⟩ hab
        have hmul : a * b = p ^ j := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha_dvd : a ∣ p ^ j := ⟨b, hmul.symm⟩
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
        by_cases hi0 : i = 0
        · subst hi0
          simp only [pow_zero, one_mul] at hmul
          subst hmul
          simp only [pow_zero, ArithmeticFunction.ofPowerSeries_apply_one, hcc w, one_mul,
            ih hvt j, ↓reduceIte]
        · have hnotpow : ¬ ∃ r, (q w) ^ r = p ^ i := by
            rintro ⟨r, hr⟩
            have hr0 : r ≠ 0 := by
              intro h0
              rw [h0, pow_zero] at hr
              exact hi0 (Nat.pow_eq_one.mp hr.symm |>.resolve_left hp.ne_one)
            have hdvd : q w ∣ p ^ i := hr ▸ dvd_pow_self (q w) hr0
            have hdvd' : q w ∣ p := hqw_prime.dvd_of_dvd_pow hdvd
            exact hqw_ne ((Nat.prime_dvd_prime_iff_eq hqw_prime hp).mp hdvd')
          rw [ArithmeticFunction.ofPowerSeries_apply hqw_prime.one_lt,
            Function.extend_apply' _ _ _ hnotpow, Pi.zero_apply, zero_mul]
          have hne : (p ^ i, b) ≠ (1, p ^ j) := by
            intro h
            have h1 : p ^ i = 1 := congrArg Prod.fst h
            exact hi0 (Nat.pow_eq_one.mp h1 |>.resolve_left hp.ne_one)
          simp [hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem1 : (1, p ^ j) ∈ (p ^ j).divisorsAntidiagonal := by
        rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨one_mul _, pow_ne_zero j hp.ne_zero⟩
      simp [hmem1]
  have hsum : ∀ x ∈ (p ^ k).divisorsAntidiagonal,
      ArithmeticFunction.ofPowerSeries (q v) (f v) x.1 *
        (∏ w ∈ s.erase v, ArithmeticFunction.ofPowerSeries (q w) (f w)) x.2 =
      if x = (p ^ k, 1) then (f v).coeff k else 0 := by
    rintro ⟨a, b⟩ hab
    have hmul : a * b = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : b ∣ p ^ k := ⟨a, (mul_comm b a).trans hmul |>.symm⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
    rw [herase (s.erase v) (Finset.notMem_erase v s) j]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [pow_zero, mul_one] at hmul
      subst hmul
      simp only [pow_zero, ↓reduceIte, mul_one, hqv]
      exact ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt (f v) k
    · have hne : (a, p ^ j) ≠ (p ^ k, 1) := by
        intro h
        have h1 : p ^ j = 1 := congrArg Prod.snd h
        exact hj0 (Nat.pow_eq_one.mp h1 |>.resolve_left hp.ne_one)
      simp [hj0, hne]
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
  have hmem2 : (p ^ k, 1) ∈ (p ^ k).divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩
  simp [hmem2, f, v]

/-- Uniqueness of the reciprocal power series of `1 - a X + q X^2` via its linear recurrence. -/
theorem invOfUnit_quad_eq_of_rec (a q : ℤ) (c : ℕ → ℤ)
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hrec : ∀ k : ℕ, c (k + 2) = a * c (k + 1) - q * c k) (k : ℕ) :
    (PowerSeries.invOfUnit
        (((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) :
          PowerSeries ℤ)) 1).coeff k = c k := by
  let P : PowerSeries ℤ :=
    ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ)
  let s : PowerSeries ℤ := PowerSeries.invOfUnit P 1
  let g : PowerSeries ℤ := PowerSeries.mk c
  have hP_cc : P.constantCoeff = (1 : ℤˣ) := by simp [P]
  have hmul : P * s = 1 := PowerSeries.mul_invOfUnit P 1 hP_cc
  have hP_coeff : ∀ i : ℕ,
      P.coeff i = if i = 0 then 1 else if i = 1 then -a else if i = 2 then q else 0 := by
    intro i
    dsimp only [P]
    rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    rcases i with _ | _ | _ | i <;> simp [Polynomial.coeff_one]
  have hg_mul : P * g = 1 := by
    ext n
    rw [PowerSeries.coeff_mul]
    rcases n with _ | _ | n
    · simp [hP_coeff, g, hc0]
    · rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
      simp [hP_coeff, g, hc0, hc1]
    · have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), P.coeff p.1 * g.coeff p.2 =
          P.coeff 0 * g.coeff (n + 2) + P.coeff 1 * g.coeff (n + 1) + P.coeff 2 * g.coeff n := by
        have hsub : ({(0, n + 2), (1, n + 1), (2, n)} : Finset (ℕ × ℕ)) ⊆
            Finset.HasAntidiagonal.antidiagonal (n + 2) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp <;> omega
        rw [← Finset.sum_subset hsub]
        · have h01 : ((0, n + 2) : ℕ × ℕ) ≠ (1, n + 1) := by simp
          have h02 : ((0, n + 2) : ℕ × ℕ) ≠ (2, n) := by simp
          have h12 : ((1, n + 1) : ℕ × ℕ) ≠ (2, n) := by simp
          rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
            Finset.sum_singleton]
          ring
        · intro x hx hnot
          have hadd : x.1 + x.2 = n + 2 := by simpa using hx
          have hgt : 3 ≤ x.1 := by
            by_contra hlt
            push Not at hlt
            apply hnot
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases x with ⟨i, j⟩
            interval_cases i
            · left; exact Prod.ext rfl (by omega)
            · right; left; exact Prod.ext rfl (by omega)
            · right; right; exact Prod.ext rfl (by omega)
          rw [hP_coeff x.1]
          have h0 : x.1 ≠ 0 := by omega
          have h1 : x.1 ≠ 1 := by omega
          have h2 : x.1 ≠ 2 := by omega
          simp [h0, h1, h2]
      rw [hsum, hP_coeff 0, hP_coeff 1, hP_coeff 2]
      simp only [g, PowerSeries.coeff_mk, ↓reduceIte, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, PowerSeries.coeff_one, Nat.succ_ne_zero]
      have := hrec n
      linarith
  have hs_eq : s = g := by
    calc s = 1 * s := (one_mul s).symm
      _ = (g * P) * s := by rw [mul_comm g P, hg_mul]
      _ = g * (P * s) := mul_assoc g P s
      _ = g * 1 := by rw [hmul]
      _ = g := mul_one g
  change s.coeff k = c k
  rw [hs_eq, PowerSeries.coeff_mk]

private theorem val_add_eq_left {K : Type*} [Field K]
    {v : Valuation K (WithZero (Multiplicative ℤ))} {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  (v.map_add_of_distinct_val h.ne').trans (max_eq_left h.le)

private theorem valuation_irreducible_eq {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
    (hϖ : Irreducible ϖ) :
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K ϖ) =
      Multiplicative.ofAdd (-1 : ℤ) := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact (IsDiscreteValuationRing.maximalIdeal R).intValuation_singleton hϖ.ne_zero
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)

theorem valuation_prime_eq (p : ℕ) (hp : p.Prime) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (p : K) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro v R K
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let e : R ≃+* ℤ_[Rat.HeightOneSpectrum.primesEquiv v] :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := primesEquiv_symm_val p hp
  have hirr_padic : Irreducible ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) :
      ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) :=
    PadicInt.irreducible_p
  have hirr : Irreducible (p : R) := by
    have hmap : e (p : R) = ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) :
        ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) := by
      rw [map_natCast]
      exact congrArg Nat.cast hpv.symm
    have hirr_e : Irreducible (e (p : R)) := hmap ▸ hirr_padic
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr_e
  simpa [map_natCast] using valuation_irreducible_eq (R := R) (K := K) hirr

theorem valuation_nat_eq_one_of_not_dvd {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (m : K) = 1 := by
  intro v R K
  have hnotmem : (m : R) ∉ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    intro h0
    have hz : residueFieldEquivZMod v (IsLocalRing.residue R (m : R)) = 0 := by
      rw [h0, map_zero]
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := primesEquiv_symm_val p hp
    rw [map_natCast] at hz
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ m :=
      (ZMod.natCast_eq_zero_iff m _).mp (by simpa using hz)
    rw [hpv] at hdvd
    exact hnd hdvd
  have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (m : R)) ≤ 1 :=
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hnotlt : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (m : R)) < 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hnotmem
  have heq : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (m : R)) = 1 :=
    le_antisymm hle (not_lt.mp hnotlt)
  simpa using heq

private theorem mem_ring_of_valuation_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {x : K}
    (hx : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  · have hval : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) ≤
        IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b) := by
      rw [map_div₀] at hx
      have hbp : (0 : WithZero (Multiplicative ℤ)) <
          IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b) := by
        rw [zero_lt_iff, map_ne_zero]
        simpa using (FaithfulSMul.algebraMap_injective R K).ne hb0
      exact (div_le_one₀ hbp).mp hx
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    have hvu : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (u : R)) = 1 := by
      have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (u : R)) ≤ 1 :=
        IsDedekindDomain.HeightOneSpectrum.valuation_le_one
          (IsDiscreteValuationRing.maximalIdeal R) (u : R)
      have hnotlt : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (u : R)) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hvv : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (v : R)) = 1 := by
      have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (v : R)) ≤ 1 :=
        IsDedekindDomain.HeightOneSpectrum.valuation_le_one
          (IsDiscreteValuationRing.maximalIdeal R) (v : R)
      have hnotlt : ¬ IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (v : R)) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
        exact IsLocalRing.notMem_maximalIdeal.mpr v.isUnit
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hvϖ := valuation_irreducible_eq (R := R) (K := K) hϖ
    simp only [map_mul, map_pow, hvu, hvv, one_mul, hvϖ] at hval
    have hnm : n ≤ m := by
      rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe,
        ← ofAdd_nsmul, ← ofAdd_nsmul, Multiplicative.ofAdd_le] at hval
      simp only [nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff] at hval
      exact_mod_cast hval
    refine ⟨(u * v⁻¹ : Rˣ) * ϖ ^ (m - n), ?_⟩
    have hpow : ϖ ^ m = ϖ ^ (m - n) * ϖ ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hnm]
    have hbv : algebraMap R K ((v : R) * ϖ ^ n) ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective R K).ne hb0
    rw [eq_div_iff hbv]
    have : (u : R) * ϖ ^ m = ((u * v⁻¹ : Rˣ) * ϖ ^ (m - n)) * ((v : R) * ϖ ^ n) := by
      rw [hpow, Units.val_mul]
      calc (u : R) * (ϖ ^ (m - n) * ϖ ^ n)
          = (u : R) * ((v⁻¹ : Rˣ) * (v : R)) * (ϖ ^ (m - n) * ϖ ^ n) := by
              rw [Units.inv_mul, mul_one]
        _ = (u : R) * (v⁻¹ : Rˣ) * ϖ ^ (m - n) * ((v : R) * ϖ ^ n) := by ring
    simpa [map_mul] using congrArg (algebraMap R K) this.symm

/-- `E₁` has additive reduction at `p = 2`, hence `localPolynomial = 1`. -/
theorem localPolynomial_E1_two :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    (E1.baseChange K).localPolynomial R = 1 := by
  intro v R K
  let W := E1.baseChange K
  let W' := W.minimal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hW'eq : W' = C • W := rfl
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K
    (IsDiscreteValuationRing.maximalIdeal R)
  have hv2 : val (2 : K) = Multiplicative.ofAdd (-1 : ℤ) := valuation_prime_eq 2 Nat.prime_two
  have hv3 : val (3 : K) = 1 := valuation_nat_eq_one_of_not_dvd Nat.prime_two (by decide)
  have hW_Δ : W.Δ = 64 := by
    simp [W, E1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  have hW_c₄ : W.c₄ = 48 := by
    simp [W, E1, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num
  have hΔ_le : val W'.Δ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  -- Since `val W.Δ = val 2^6`, `val W'.Δ ≤ 1` directly forces `1 ≤ val (C.u : K)`!
  have hval_u : 1 ≤ val (C.u : K) := by
    rw [hW'eq, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_Δ,
      show (64 : K) = (2 : K) ^ 6 by norm_num, map_pow] at hΔ_le
    have hu_ne : val (C.u : K) ≠ 0 := by simp [val, C.u.ne_zero]
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hu_ne
    rw [← hg] at hΔ_le ⊢
    rw [hv2] at hΔ_le
    rw [← WithZero.coe_one, WithZero.coe_le_coe]
    rw [← WithZero.coe_inv, ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_le_coe] at hΔ_le
    have hadd : Multiplicative.toAdd (g⁻¹ ^ 12 * (Multiplicative.ofAdd (-1 : ℤ)) ^ 6) ≤
        Multiplicative.toAdd (1 : Multiplicative ℤ) := hΔ_le
    simp only [toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at hadd
    change (0 : ℤ) ≤ Multiplicative.toAdd g
    omega
  have h2_lt_1 : val (2 : K) < 1 := by
    rw [hv2, ← WithZero.coe_one, WithZero.coe_lt_coe]; decide
  have hΔ_lt : val W'.Δ < 1 := by
    rw [hW'eq, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_Δ,
      show (64 : K) = (2 : K) ^ 6 by norm_num, map_pow]
    have hu_inv : (val (C.u : K))⁻¹ ^ 12 ≤ 1 :=
      pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hval_u)
    calc (val (C.u : K))⁻¹ ^ 12 * val (2 : K) ^ 6
        ≤ 1 * val (2 : K) ^ 6 := mul_le_mul' hu_inv le_rfl
      _ = val (2 : K) ^ 6 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le h2_lt_1 (by decide)
  have hc₄_lt : val W'.c₄ < 1 := by
    rw [hW'eq, variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hW_c₄,
      show (48 : K) = (2 : K) ^ 4 * (3 : K) by norm_num, map_mul, map_pow, hv3, mul_one]
    have hu_inv : (val (C.u : K))⁻¹ ^ 4 ≤ 1 :=
      pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hval_u)
    calc (val (C.u : K))⁻¹ ^ 4 * val (2 : K) ^ 4
        ≤ 1 * val (2 : K) ^ 4 := mul_le_mul' hu_inv le_rfl
      _ = val (2 : K) ^ 4 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le h2_lt_1 (by decide)
  have hadd : W'.HasAdditiveReduction R := ⟨hΔ_lt, hc₄_lt⟩
  have hng : ¬ W'.HasGoodReduction R := hadd.not_hasGoodReduction R
  have hnm : ¬ W'.HasMultiplicativeReduction R := hadd.not_hasMultiplicativeReduction R
  have hnsm : ¬ W'.HasSplitMultiplicativeReduction R :=
    fun h => hnm h.toHasMultiplicativeReduction
  classical
  change W.localPolynomial R = 1
  rw [WeierstrassCurve.localPolynomial]
  change (if W'.HasGoodReduction R then _ else if W'.HasSplitMultiplicativeReduction R then _
    else if W'.HasMultiplicativeReduction R then _ else 1) = 1
  rw [if_neg hng, if_neg hnsm, if_neg hnm]

theorem LFunction_E1_prime_pow_two {k : ℕ} (hk : 1 ≤ k) : E1.LFunction (2 ^ k) = 0 := by
  rw [LFunction_prime_pow E1 Nat.prime_two k]
  simp only [WeierstrassCurve.localPowerSeries, localPolynomial_E1_two, Polynomial.coe_one]
  have h : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using (PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) (1 : ℤˣ) (by simp))
  rw [h, PowerSeries.coeff_one]
  simp [show k ≠ 0 by omega]

theorem natCard_point_map_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have heq : ∀ x y : F₁, (W.map e.toRingHom).toAffine.Nonsingular (e x) (e y) ↔
      W.toAffine.Nonsingular x y := by
    intro x y
    rw [(W.map e.toRingHom).toAffine.nonsingular_iff' (e x) (e y),
      (W.map e.toRingHom).toAffine.equation_iff (e x) (e y),
      W.toAffine.nonsingular_iff' x y, W.toAffine.equation_iff x y]
    change ((e y) ^ 2 + e W.a₁ * e x * e y + e W.a₃ * e y =
        (e x) ^ 3 + e W.a₂ * (e x) ^ 2 + e W.a₄ * e x + e W.a₆ ∧
        (e W.a₁ * e y - (3 * (e x) ^ 2 + 2 * e W.a₂ * e x + e W.a₄) ≠ 0 ∨
          2 * e y + e W.a₁ * e x + e W.a₃ ≠ 0)) ↔
      (y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ∧
        (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ≠ 0 ∨ 2 * y + W.a₁ * x + W.a₃ ≠ 0))
    have hmap : ∀ a b : F₁, e a = e b ↔ a = b := fun a b => e.injective.eq_iff
    have hne : ∀ a : F₁, e a ≠ 0 ↔ a ≠ 0 :=
      fun a => not_congr (by rw [← map_zero e]; exact hmap a 0)
    constructor
    · rintro ⟨h1, h2 | h3⟩
      · refine ⟨(hmap _ _).mp (by simpa [map_add, map_mul, map_pow] using h1), Or.inl ?_⟩
        exact (hne _).mp (by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h2)
      · refine ⟨(hmap _ _).mp (by simpa [map_add, map_mul, map_pow] using h1), Or.inr ?_⟩
        exact (hne _).mp (by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h3)
    · rintro ⟨h1, h2 | h3⟩
      · refine ⟨by simpa [map_add, map_mul, map_pow] using congrArg e h1, Or.inl ?_⟩
        exact (hne _).mpr h2 |> fun h => by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h
      · refine ⟨by simpa [map_add, map_mul, map_pow] using congrArg e h1, Or.inr ?_⟩
        exact (hne _).mpr h3 |> fun h => by simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using h
  refine (Nat.card_congr ?_).symm
  refine
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) ((heq x y).mpr h)
      invFun := fun Q => match Q with
        | .zero => .zero
        | .some x y h =>
          .some (e.symm x) (e.symm y) ((heq (e.symm x) (e.symm y)).mp (by simpa using h))
      left_inv := fun P => by cases P with | zero => rfl | some x y h => simp
      right_inv := fun Q => by cases Q with | zero => rfl | some x y h => simp }

theorem natCard_point_variableChange {F : Type*} [Field F]
    (C : VariableChange F) (W : WeierstrassCurve F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have heq : ∀ x y : F, (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) := by
    intro x y
    rw [(C • W).toAffine.nonsingular_iff_variableChange x y,
      W.toAffine.nonsingular_iff_variableChange, ← mul_smul]
    let D : VariableChange F := VariableChange.mk C.u 0 C.s 0
    let T : VariableChange F :=
      VariableChange.mk 1 ((C.u : F) ^ 2 * x + C.r) 0
        ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t)
    have hmul : VariableChange.mk 1 x 0 y * C = D * T := by
      simp only [D, T, VariableChange.mul_def]
      congr 1
      · simp
      · simp; ring
      · simp
      · simp; ring
    rw [hmul, mul_smul]
    set W₀ := T • W
    rw [(D • W₀).toAffine.nonsingular_zero, W₀.toAffine.nonsingular_zero]
    have ha6 : (D • W₀).a₆ = (C.u : F)⁻¹ ^ 6 * W₀.a₆ := by
      simp [D, variableChange_a₆, Units.val_inv_eq_inv_val]
    have ha3 : (D • W₀).a₃ = (C.u : F)⁻¹ ^ 3 * W₀.a₃ := by
      simp [D, variableChange_a₃, Units.val_inv_eq_inv_val]
    have ha4 : (D • W₀).a₄ = (C.u : F)⁻¹ ^ 4 * (W₀.a₄ - C.s * W₀.a₃) := by
      simp [D, variableChange_a₄, Units.val_inv_eq_inv_val]
    change (D • W₀).a₆ = 0 ∧ ((D • W₀).a₃ ≠ 0 ∨ (D • W₀).a₄ ≠ 0) ↔
      W₀.a₆ = 0 ∧ (W₀.a₃ ≠ 0 ∨ W₀.a₄ ≠ 0)
    rw [ha6, ha3, ha4]
    have h6 : (C.u : F)⁻¹ ^ 6 * W₀.a₆ = 0 ↔ W₀.a₆ = 0 := by simp
    have h3 : (C.u : F)⁻¹ ^ 3 * W₀.a₃ ≠ 0 ↔ W₀.a₃ ≠ 0 := by simp
    have h4 : (C.u : F)⁻¹ ^ 4 * (W₀.a₄ - C.s * W₀.a₃) ≠ 0 ↔ W₀.a₄ - C.s * W₀.a₃ ≠ 0 := by simp
    rw [h6, h3, h4]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · refine ⟨h1, ?_⟩
        by_cases h30 : W₀.a₃ = 0
        · right; simpa [h30] using h2
        · left; exact h30
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · refine ⟨h1, ?_⟩
        by_cases h30 : W₀.a₃ = 0
        · right; simpa [h30] using h2
        · left; exact h30
  refine Nat.card_congr ?_
  refine
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ ((heq x y).mp h)
      invFun := fun Q => match Q with
        | .zero => .zero
        | .some x y h =>
          .some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
            ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
            ((heq ((C.u : F)⁻¹ ^ 2 * (x - C.r))
              ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))).mpr (by
                have hu : (C.u : F) ≠ 0 := C.u.ne_zero
                have hx : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.r = x := by
                  field_simp [hu]; ring
                have hy : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
                    C.s * (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.t = y := by
                  field_simp [hu]; ring
                rw [hx, hy]; exact h))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu]; ring)
      right_inv := fun Q => by
        cases Q with
        | zero => rfl
        | some x y h =>
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu]; ring) }

theorem localPolynomial_E1_good {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    let E_mod : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
    let a_p : ℤ := (p : ℤ) + 1 - (Nat.card E_mod.toAffine.Point : ℤ)
    (E1.baseChange K).localPolynomial R =
      1 - Polynomial.C a_p * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
  intro v R K E_mod a_p
  let W := E1.baseChange K
  let W' := W.minimal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hW'eq : W' = C • W := rfl
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K
    (IsDiscreteValuationRing.maximalIdeal R)
  have hv2 : val (2 : K) = 1 := valuation_nat_eq_one_of_not_dvd hp (by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hv64 : val (64 : K) = 1 := by
    rw [show (64 : K) = (2 : K) ^ 6 by norm_num, map_pow, hv2, one_pow]
  let W_int : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  have hW_int : W = W_int.baseChange K := by
    ext <;> simp [W, E1, W_int, WeierstrassCurve.baseChange]
  have hW_isInt : W.IsIntegral R := ⟨⟨W_int, hW_int⟩⟩
  have hW_Δ : val W.Δ = 1 := by
    have hΔ : W.Δ = 64 := by
      simp [W, E1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
    rw [hΔ, hv64]
  have hW'_Δ : val W'.Δ = 1 := by
    have hle : val W'.Δ ≤ 1 := by
      rw [← WeierstrassCurve.integralModel_Δ_eq R W']
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    have hge : 1 ≤ val W'.Δ := by
      have hmax := (inferInstance : W'.IsMinimal R).val_Δ_maximal
      have h1_int : ((C⁻¹ : VariableChange K) • W').IsIntegral R := by
        simpa [hW'eq] using hW_isInt
      have h1 : W'.IsIntegral R := inferInstance
      have haux_W' : (WeierstrassCurve.valuation_Δ_aux R W').1 = val W'.Δ := by
        simp [WeierstrassCurve.valuation_Δ_aux, h1, val]
      have haux_W : (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1 = 1 := by
        have hCW : C⁻¹ • W' = W := by simp [hW'eq]
        rw [WeierstrassCurve.valuation_Δ_aux, dif_pos h1_int]
        change val (C⁻¹ • W').Δ = 1
        rw [hCW, hW_Δ]
      have hcmp := hmax.2 h1_int
      have hle_aux : WeierstrassCurve.valuation_Δ_aux R W' ≤
          WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W') := by
        change (WeierstrassCurve.valuation_Δ_aux R W').1 ≤
          (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1
        rw [haux_W', haux_W]; exact hle
      have hge_aux : WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W') ≤
          WeierstrassCurve.valuation_Δ_aux R W' := by
        simpa [one_smul] using hcmp (by simpa [one_smul] using hle_aux)
      change (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R W').1 at hge_aux
      rwa [haux_W', haux_W] at hge_aux
    exact le_antisymm hle hge
  have hgood : W'.HasGoodReduction R := ⟨hW'_Δ⟩
  have hval_u : val (C.u : K) = 1 := by
    have h1 : (val (C.u : K))⁻¹ ^ 12 = 1 := by
      have := hW'_Δ
      rwa [hW'eq, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀,
        hW_Δ, mul_one] at this
    have hu0 : val (C.u : K) ≠ 0 := by simp [val, C.u.ne_zero]
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hu0
    rw [← hg] at h1 ⊢
    rw [← WithZero.coe_inv, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at h1
    rw [← WithZero.coe_one, WithZero.coe_inj]
    have : (12 : ℤ) * (-Multiplicative.toAdd g) = 0 := by
      simpa [toAdd_pow, toAdd_inv] using congrArg Multiplicative.toAdd h1
    have hg_eq : Multiplicative.toAdd g = 0 := by omega
    exact Multiplicative.toAdd.injective (by simpa using hg_eq)
  have ha₁ : val W'.a₁ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₁_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have ha₃ : val W'.a₃ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₃_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have ha₆ : val W'.a₆ ≤ 1 := by
    rw [← WeierstrassCurve.integralModel_a₆_eq R W']
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hW_a₁ : W.a₁ = 0 := by simp [W, E1]
  have hW_a₂ : W.a₂ = 0 := by simp [W, E1]
  have hW_a₃ : W.a₃ = 0 := by simp [W, E1]
  have hW_a₄ : W.a₄ = -1 := by simp [W, E1]
  have hW_a₆ : W.a₆ = 0 := by simp [W, E1]
  have hucancel : ∀ (n : ℕ) (x : K), (C.u : K) ^ n * ((↑(C.u⁻¹) : K) ^ n * x) = x := by
    intro n x
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hv_s : val C.s ≤ 1 := by
    have hu1 : 2 * C.s = (C.u : K) * W'.a₁ := by
      rw [hW'eq, variableChange_a₁, hW_a₁]; simp
    have := congrArg val hu1
    rw [map_mul, hv2, one_mul, map_mul, hval_u, one_mul] at this
    exact this.le.trans ha₁
  have hv_t : val C.t ≤ 1 := by
    have hu3 : 2 * C.t = (C.u : K) ^ 3 * W'.a₃ := by
      rw [hW'eq, variableChange_a₃, hW_a₁, hW_a₃, hucancel 3]; ring
    have := congrArg val hu3
    rw [map_mul, hv2, one_mul, map_mul, map_pow, hval_u, one_pow, one_mul] at this
    exact this.le.trans ha₃
  have hv_r : val C.r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hu6 : C.r ^ 3 + -C.r = C.t ^ 2 + (C.u : K) ^ 6 * W'.a₆ := by
      have h6 : (C.u : K) ^ 6 * W'.a₆ = -C.r + C.r ^ 3 - C.t ^ 2 := by
        rw [hW'eq, variableChange_a₆, hW_a₁, hW_a₂, hW_a₃, hW_a₄, hW_a₆, hucancel 6]; ring
      linear_combination -h6
    have hr_pos : (0 : WithZero (Multiplicative ℤ)) < val C.r := lt_trans zero_lt_one hgt
    have hr2_pos : (0 : WithZero (Multiplicative ℤ)) < val C.r ^ 2 := by
      rw [pow_two]; exact mul_pos hr_pos hr_pos
    have hlt : val (-C.r) < val (C.r ^ 3) := by
      rw [Valuation.map_neg, map_pow]
      have h1 : val C.r < val C.r ^ 2 := by
        rw [pow_two]; exact lt_mul_of_one_lt_right hr_pos hgt
      have h2 : val C.r ^ 2 < val C.r ^ 3 := by
        rw [pow_succ (val C.r) 2]; exact lt_mul_of_one_lt_right hr2_pos hgt
      exact lt_trans h1 h2
    have hlhs : val (C.r ^ 3 + -C.r) = val C.r ^ 3 := by
      rw [val_add_eq_left hlt, map_pow]
    have hrhs : val (C.t ^ 2 + (C.u : K) ^ 6 * W'.a₆) ≤ 1 := by
      refine (val.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hv_t
      · rw [map_mul, map_pow, hval_u, one_pow, one_mul]; exact ha₆
    have hgt3 : 1 < val C.r ^ 3 := one_lt_pow₀ hgt (by decide)
    rw [hu6] at hlhs
    exact not_lt_of_ge (hlhs ▸ hrhs) hgt3
  obtain ⟨uR, huR⟩ := mem_ring_of_valuation_le_one (R := R) hval_u.le
  obtain ⟨uInvR, huInvR⟩ := mem_ring_of_valuation_le_one (R := R)
    (show val ((C.u : K)⁻¹) ≤ 1 by rw [map_inv₀, hval_u, inv_one])
  obtain ⟨rR, hrR⟩ := mem_ring_of_valuation_le_one (R := R) hv_r
  obtain ⟨sR, hsR⟩ := mem_ring_of_valuation_le_one (R := R) hv_s
  obtain ⟨tR, htR⟩ := mem_ring_of_valuation_le_one (R := R) hv_t
  have hu_mul : uR * uInvR = 1 := (FaithfulSMul.algebraMap_injective R K) (by
    rw [map_mul, map_one, huR, huInvR, mul_inv_cancel₀ C.u.ne_zero])
  have hu_mul' : uInvR * uR = 1 := by rw [mul_comm, hu_mul]
  let C_R : VariableChange R := ⟨⟨uR, uInvR, hu_mul, hu_mul'⟩, rR, sR, tR⟩
  have hC_map : C_R.map (algebraMap R K) = C := by
    have hmk : C = VariableChange.mk C.u C.r C.s C.t := rfl
    rw [hmk]
    simp only [VariableChange.map, C_R]
    congr 1
    exact Units.ext huR
  have hint_eq : W'.integralModel R = C_R • W_int := by
    have hinj := FaithfulSMul.algebraMap_injective R K
    have hmap_eq : (W'.integralModel R).baseChange K = (C_R • W_int).baseChange K := by
      rw [WeierstrassCurve.baseChange_integralModel_eq R W', hW'eq, hW_int, ← hC_map]
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_variableChange]
    have ha1 : algebraMap R K (W'.integralModel R).a₁ = algebraMap R K (C_R • W_int).a₁ :=
      congrArg WeierstrassCurve.a₁ hmap_eq
    have ha2 : algebraMap R K (W'.integralModel R).a₂ = algebraMap R K (C_R • W_int).a₂ :=
      congrArg WeierstrassCurve.a₂ hmap_eq
    have ha3 : algebraMap R K (W'.integralModel R).a₃ = algebraMap R K (C_R • W_int).a₃ :=
      congrArg WeierstrassCurve.a₃ hmap_eq
    have ha4 : algebraMap R K (W'.integralModel R).a₄ = algebraMap R K (C_R • W_int).a₄ :=
      congrArg WeierstrassCurve.a₄ hmap_eq
    have ha6 : algebraMap R K (W'.integralModel R).a₆ = algebraMap R K (C_R • W_int).a₆ :=
      congrArg WeierstrassCurve.a₆ hmap_eq
    cases hW1 : W'.integralModel R
    cases hW2 : C_R • W_int
    rw [hW1, hW2] at ha1 ha2 ha3 ha4 ha6
    congr 1
    · exact hinj ha1
    · exact hinj ha2
    · exact hinj ha3
    · exact hinj ha4
    · exact hinj ha6
  have hcard_eq : Nat.card (W'.reduction R).toAffine.Point = Nat.card E_mod.toAffine.Point := by
    have : Fact p.Prime := ⟨hp⟩
    let e := residueFieldEquivZMod v
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := primesEquiv_symm_val p hp
    let e' : ResidueField R ≃+* ZMod p := e.trans (ZMod.ringEquivCongr hpv)
    rw [← natCard_point_map_equiv e' (W'.reduction R)]
    have hred : (W'.reduction R).map e'.toRingHom =
        (C_R.map (e'.toRingHom.comp (IsLocalRing.residue R))) • E_mod := by
      rw [WeierstrassCurve.reduction, hint_eq, WeierstrassCurve.map_map,
        ← WeierstrassCurve.map_variableChange]
      congr 1
      ext <;> simp [W_int, E_mod]
    rw [hred, natCard_point_variableChange]
  have hq : (Nat.card (ResidueField R) : ℤ) = (p : ℤ) := by
    rw [residueCard v, primesEquiv_symm_val p hp]
  classical
  change W.localPolynomial R = _
  rw [WeierstrassCurve.localPolynomial]
  change (if W'.HasGoodReduction R then
      1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
        (Nat.card (W'.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
    else _) = _
  rw [if_pos hgood, hq, hcard_eq]

/-! ### Part 2: Point counting on `E₁ mod p` & Gauss's 1814 Jacobi-sum theorem -/

private theorem legendreSym_zmod_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    legendreSym p ((a * b).val : ℤ) =
      legendreSym p (a.val : ℤ) * legendreSym p (b.val : ℤ) := by
  rw [legendreSym.mod p ((a * b).val : ℤ)]
  have hmod : (((a * b).val : ℤ) % p) = ((a.val : ℤ) * (b.val : ℤ)) % p := by
    have : (((a * b).val : ℤ) : ZMod p) = (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod p) := by simp
    have hdvd : (p : ℤ) ∣ ((a * b).val : ℤ) - (a.val : ℤ) * (b.val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp this.symm
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  rw [hmod, ← legendreSym.mod p ((a.val : ℤ) * (b.val : ℤ)), legendreSym.mul]

theorem card_sq_eq_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ZMod p) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Fintype.card {y : ZMod p // y ^ 2 = a} : ℤ) = 1 + legendreSym p a.val := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · subst ha
    have hcard : Fintype.card {y : ZMod p // y ^ 2 = (0 : ZMod p)} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp⟩, fun ⟨y, hy⟩ => Subtype.ext (sq_eq_zero_iff.mp hy)⟩
    simp
  · have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
    by_cases hsq : IsSquare a
    · obtain ⟨r, hr⟩ := hsq
      have hr2 : r ^ 2 = a := by simpa [sq] using hr.symm
      have hr0 : r ≠ 0 := fun h0 => ha (by rw [← hr2, h0]; simp)
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      have hrneg : r ≠ -r := by
        intro h
        have : (2 : ZMod p) * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).elim h2ne hr0
      have hcard : Fintype.card {y : ZMod p // y ^ 2 = a} = 2 := by
        have hfin : ({y : ZMod p // y ^ 2 = a}) ≃ ({r, -r} : Finset (ZMod p)) :=
          { toFun := fun ⟨y, hy⟩ => ⟨y, by
              have hsub : (y - r) * (y + r) = 0 := by linear_combination hy - hr2
              rcases mul_eq_zero.mp hsub with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))⟩
            invFun := fun ⟨y, hy⟩ => ⟨y, by
              rcases Finset.mem_insert.mp hy with rfl | h2
              · exact hr2
              · rw [Finset.mem_singleton.mp h2]; simpa using hr2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr hfin, Fintype.card_coe, Finset.card_pair hrneg]
      have hleg : legendreSym p (a.val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff p (by rwa [hcast]), hcast]
        exact ⟨r, hr⟩
      rw [hcard, hleg]; norm_num
    · have hcard : Fintype.card {y : ZMod p // y ^ 2 = a} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨y, hy⟩ => hsq ⟨y, by simpa [sq] using hy.symm⟩⟩
      have hleg : legendreSym p (a.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff p, hcast]
        exact hsq
      rw [hcard, hleg]; norm_num

theorem card_points_E1_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    haveI : Fact p.Prime := ⟨hp⟩
    let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
    (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) =
      - ∑ x : ZMod p, legendreSym p (x ^ 3 - x).val := by
  have : Fact p.Prime := ⟨hp⟩
  intro E
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hns : ∀ x y : ZMod p, y ^ 2 = x ^ 3 - x → E.toAffine.Nonsingular x y := by
    intro x y hxy
    rw [E.toAffine.nonsingular_iff' x y, E.toAffine.equation_iff x y]
    refine ⟨by change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -1 * x + 0
               linear_combination hxy, ?_⟩
    by_cases hy : y = 0
    · left
      change 0 * y - (3 * x ^ 2 + 2 * 0 * x + -1) ≠ 0
      intro h3
      rw [hy, zero_pow (by decide)] at hxy
      have hfac : x * (x ^ 2 - 1) = 0 := by linear_combination -hxy
      rcases mul_eq_zero.mp hfac with rfl | hx2
      · have : (1 : ZMod p) = 0 := by linear_combination h3
        exact one_ne_zero this
      · have h2 : (2 : ZMod p) = 0 := by linear_combination -(h3 + 3 * hx2)
        exact h2ne h2
    · right
      change 2 * y + 0 * x + 0 ≠ 0
      simpa using mul_ne_zero h2ne hy
  have hsol : ∀ x y : ZMod p, E.toAffine.Nonsingular x y → y ^ 2 = x ^ 3 - x := by
    intro x y h
    have heq := ((E.toAffine.nonsingular_iff x y).mp h).1
    rw [E.toAffine.equation_iff x y] at heq
    change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + -1 * x + 0 at heq
    linear_combination heq
  let S := Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 - x}
  have hequiv : E.toAffine.Point ≃ Option S :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨x, ⟨y, hsol x y h⟩⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨x, ⟨y, h⟩⟩ => .some x y (hns x y h)
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by rcases o with _ | ⟨x, ⟨y, h⟩⟩ <;> rfl }
  have hcard : Nat.card E.toAffine.Point = 1 + Fintype.card S := by
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_option, add_comm]
  rw [hcard, Nat.cast_add, Nat.cast_one, Fintype.card_sigma, Nat.cast_sum]
  have hsum : ∑ x : ZMod p, (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - x} : ℤ) =
      (p : ℤ) + ∑ x : ZMod p, legendreSym p (x ^ 3 - x).val := by
    calc ∑ x : ZMod p, (Fintype.card {y : ZMod p // y ^ 2 = x ^ 3 - x} : ℤ)
        = ∑ x : ZMod p, (1 + legendreSym p (x ^ 3 - x).val) :=
          Finset.sum_congr rfl fun x _ => card_sq_eq_zmod hp hp2 _
      _ = (∑ _x : ZMod p, (1 : ℤ)) + ∑ x : ZMod p, legendreSym p (x ^ 3 - x).val :=
          Finset.sum_add_distrib
      _ = (p : ℤ) + ∑ x : ZMod p, legendreSym p (x ^ 3 - x).val := by simp [ZMod.card]
  rw [hsum]; ring

theorem ap_E1_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    haveI : Fact p.Prime := ⟨hp⟩
    let E_1 : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
    ((p : ℤ) + 1 - (Nat.card E_1.toAffine.Point : ℤ)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro E_1
  have hp2 : p ≠ 2 := by omega
  rw [card_points_E1_mod_p hp hp2, neg_eq_zero]
  have hneg : ∑ u : ZMod p, legendreSym p (u ^ 3 - u).val =
      - ∑ u : ZMod p, legendreSym p (u ^ 3 - u).val := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have halg : (-u) ^ 3 - (-u) = (-1 : ZMod p) * (u ^ 3 - u) := by ring
    change legendreSym p (((-u) ^ 3 - (-u)).val : ℤ) = _
    rw [halg, legendreSym_zmod_mul]
    have hneg1 : legendreSym p ((-1 : ZMod p).val : ℤ) = -1 := by
      have hcast : legendreSym p ((-1 : ZMod p).val : ℤ) = legendreSym p (-1 : ℤ) := by
        rw [legendreSym.mod p ((-1 : ZMod p).val : ℤ), legendreSym.mod p (-1 : ℤ)]
        congr 1
        have : (((-1 : ZMod p).val : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by simp
        have hdvd : (p : ℤ) ∣ ((-1 : ZMod p).val : ℤ) - (-1 : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp this.symm
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      rw [hcast, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]
    rw [hneg1, neg_one_mul]
  omega

/-! ### Part 3: Primary Gaussian integers & `cTheta` -/

/-- A Gaussian integer `α = u + v i` is primary (`α ≡ 1 (mod 2 + 2i)`) iff `u` is odd, `v` is even,
and `u + v ≡ 1 (mod 4)`. -/
def IsPrimary (α : GaussianInt) : Prop :=
  α.re % 2 = 1 ∧ α.im % 2 = 0 ∧ (α.re + α.im) % 4 = 1

instance : DecidablePred IsPrimary := fun α =>
  show Decidable (α.re % 2 = 1 ∧ α.im % 2 = 0 ∧ (α.re + α.im) % 4 = 1) from inferInstance

theorem isPrimary_one : IsPrimary 1 := by
  decide

theorem isPrimary_mul {α β : GaussianInt} (hα : IsPrimary α) (hβ : IsPrimary β) :
    IsPrimary (α * β) := by
  rcases hα with ⟨hα1, hα2, hα4⟩
  rcases hβ with ⟨hβ1, hβ2, hβ4⟩
  have hre : (α * β).re = α.re * β.re - α.im * β.im := by
    change α.re * β.re + (-1) * α.im * β.im = _; ring
  have him : (α * β).im = α.re * β.im + α.im * β.re := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [hre, Int.sub_emod, Int.mul_emod, hα1, hβ1, hα2, hβ2]
  · simp [him, Int.add_emod, Int.mul_emod, hα1, hβ2, hα2, hβ1]
  · rw [hre, him]
    have h4 : α.re * β.re - α.im * β.im + (α.re * β.im + α.im * β.re) =
        (α.re + α.im) * (β.re + β.im) - 2 * α.im * β.im := by ring
    rw [h4]
    have hmul4 : ((α.re + α.im) * (β.re + β.im)) % 4 = 1 := by
      rw [Int.mul_emod, hα4, hβ4]; norm_num
    have h2v : (2 * α.im * β.im) % 4 = 0 := by
      have ha : α.im = 2 * (α.im / 2) := by omega
      have hb : β.im = 2 * (β.im / 2) := by omega
      rw [ha, hb]
      have : 2 * (2 * (α.im / 2)) * (2 * (β.im / 2)) = 4 * (2 * (α.im / 2) * (β.im / 2)) := by ring
      omega
    omega

theorem isPrimary_star {α : GaussianInt} (hα : IsPrimary α) : IsPrimary (star α) := by
  rcases hα with ⟨h1, h2, h4⟩
  change α.re % 2 = 1 ∧ (-α.im) % 2 = 0 ∧ (α.re + -α.im) % 4 = 1
  omega

/-- Every unit of `ℤ[i]` is `1, -1, i, -i`. -/
theorem gaussianInt_unit_cases {ε : GaussianInt} (hε : IsUnit ε) :
    ε = 1 ∨ ε = -1 ∨ ε = ⟨0, 1⟩ ∨ ε = ⟨0, -1⟩ := by
  have hn : ε.norm = 1 := by
    have h1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) ε).mpr hε
    exact h1
  have hsq : ε.re ^ 2 + ε.im ^ 2 = 1 := by
    have : ε.norm = ε.re * ε.re - (-1) * ε.im * ε.im := rfl
    linarith
  have hre1 : -1 ≤ ε.re := by by_contra h; push Not at h; nlinarith [sq_nonneg ε.im]
  have hre2 : ε.re ≤ 1 := by by_contra h; push Not at h; nlinarith [sq_nonneg ε.im]
  have him1 : -1 ≤ ε.im := by by_contra h; push Not at h; nlinarith [sq_nonneg ε.re]
  have him2 : ε.im ≤ 1 := by by_contra h; push Not at h; nlinarith [sq_nonneg ε.re]
  rcases ε with ⟨u, v⟩
  dsimp at hsq hre1 hre2 him1 him2
  interval_cases u <;> interval_cases v <;> simp_all <;> decide

/-- If `α` has odd norm, there is a unique unit `ε` such that `IsPrimary (ε * α)`. -/
theorem existsUnique_primary_unit {α : GaussianInt} (hodd : α.norm % 2 = 1) :
    ∃! ε : GaussianInt, IsUnit ε ∧ IsPrimary (ε * α) := by
  have hnorm : α.norm = α.re ^ 2 + α.im ^ 2 := by
    change α.re * α.re - (-1) * α.im * α.im = _; ring
  have hpar : (α.re % 2 = 1 ∧ α.im % 2 = 0) ∨ (α.re % 2 = 0 ∧ α.im % 2 = 1) := by
    have hr := Int.emod_two_eq_zero_or_one α.re
    have hi := Int.emod_two_eq_zero_or_one α.im
    rcases hr with hr0 | hr1 <;> rcases hi with hi0 | hi1
    · exfalso; rw [hnorm] at hodd
      have : (α.re ^ 2 + α.im ^ 2) % 2 = 0 := by
        simp [Int.add_emod, pow_two, Int.mul_emod, hr0, hi0]
      omega
    · right; exact ⟨hr0, hi1⟩
    · left; exact ⟨hr1, hi0⟩
    · exfalso; rw [hnorm] at hodd
      have : (α.re ^ 2 + α.im ^ 2) % 2 = 0 := by
        simp [Int.add_emod, pow_two, Int.mul_emod, hr1, hi1]
      omega
  have hi_unit : IsUnit (⟨0, 1⟩ : GaussianInt) :=
    (Zsqrtd.norm_eq_one_iff' (by decide) ⟨0, 1⟩).mp (by decide)
  have hni_unit : IsUnit (⟨0, -1⟩ : GaussianInt) :=
    (Zsqrtd.norm_eq_one_iff' (by decide) ⟨0, -1⟩).mp (by decide)
  rcases α with ⟨u, v⟩
  dsimp at hpar
  have h_1 : IsPrimary ((1 : GaussianInt) * ⟨u, v⟩) ↔ u % 2 = 1 ∧ v % 2 = 0 ∧ (u + v) % 4 = 1 := by
    rw [one_mul]; rfl
  have h_n1 : IsPrimary ((-1 : GaussianInt) * ⟨u, v⟩) ↔ (-u) % 2 = 1 ∧ (-v) % 2 = 0 ∧ (-u + -v) % 4 = 1 := by
    rw [neg_mul, one_mul]; rfl
  have h_i : IsPrimary ((⟨0, 1⟩ : GaussianInt) * ⟨u, v⟩) ↔ (-v) % 2 = 1 ∧ u % 2 = 0 ∧ (-v + u) % 4 = 1 := by
    change (0 * u + -1 * 1 * v) % 2 = 1 ∧ (0 * v + 1 * u) % 2 = 0 ∧
      ((0 * u + -1 * 1 * v) + (0 * v + 1 * u)) % 4 = 1 ↔ _
    simp
  have h_ni : IsPrimary ((⟨0, -1⟩ : GaussianInt) * ⟨u, v⟩) ↔ v % 2 = 1 ∧ (-u) % 2 = 0 ∧ (v + -u) % 4 = 1 := by
    change (0 * u + -1 * -1 * v) % 2 = 1 ∧ (0 * v + -1 * u) % 2 = 0 ∧
      ((0 * u + -1 * -1 * v) + (0 * v + -1 * u)) % 4 = 1 ↔ _
    simp
  have hunique : ∀ ε₁ ε₂ : GaussianInt, IsUnit ε₁ → IsPrimary (ε₁ * ⟨u, v⟩) →
      IsUnit ε₂ → IsPrimary (ε₂ * ⟨u, v⟩) → ε₁ = ε₂ := by
    intro ε₁ ε₂ h1 hp1 h2 hp2
    rcases gaussianInt_unit_cases h1 with rfl | rfl | rfl | rfl <;>
    rcases gaussianInt_unit_cases h2 with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso
       rw [h_1] at *; rw [h_n1] at *; rw [h_i] at *; rw [h_ni] at *
       omega)
  rcases hpar with ⟨hr, hi⟩ | ⟨hr, hi⟩
  · by_cases h4 : (u + v) % 4 = 1
    · refine ⟨1, ⟨isUnit_one, h_1.mpr ⟨hr, hi, h4⟩⟩, fun ε ⟨hu, hp⟩ => ?_⟩
      exact hunique ε 1 hu hp isUnit_one (h_1.mpr ⟨hr, hi, h4⟩)
    · have hp_n1 : IsPrimary ((-1 : GaussianInt) * ⟨u, v⟩) := h_n1.mpr (by omega)
      refine ⟨-1, ⟨isUnit_one.neg, hp_n1⟩, fun ε ⟨hu, hp⟩ => ?_⟩
      exact hunique ε (-1) hu hp isUnit_one.neg hp_n1
  · by_cases h4 : (-v + u) % 4 = 1
    · have hp_i : IsPrimary ((⟨0, 1⟩ : GaussianInt) * ⟨u, v⟩) := h_i.mpr (by omega)
      refine ⟨⟨0, 1⟩, ⟨hi_unit, hp_i⟩, fun ε ⟨hu, hp⟩ => ?_⟩
      exact hunique ε ⟨0, 1⟩ hu hp hi_unit hp_i
    · have hp_ni : IsPrimary ((⟨0, -1⟩ : GaussianInt) * ⟨u, v⟩) := h_ni.mpr (by omega)
      refine ⟨⟨0, -1⟩, ⟨hni_unit, hp_ni⟩, fun ε ⟨hu, hp⟩ => ?_⟩
      exact hunique ε ⟨0, -1⟩ hu hp hni_unit hp_ni

theorem primary_eq_of_associated {α β : GaussianInt} (hα : IsPrimary α) (hβ : IsPrimary β)
    (hass : Associated α β) : α = β := by
  obtain ⟨u, rfl⟩ := hass
  have hodd : α.norm % 2 = 1 := by
    have hn : α.norm = α.re ^ 2 + α.im ^ 2 := by
      change α.re * α.re - (-1) * α.im * α.im = _; ring
    simp [hn, pow_two, Int.add_emod, Int.mul_emod, hα.1, hα.2.1]
  obtain ⟨_, _, huniq⟩ := existsUnique_primary_unit hodd
  have hu1 : (u : GaussianInt) = 1 := by
    have h1 := huniq 1 ⟨isUnit_one, by simpa using hα⟩
    have h2 := huniq (u : GaussianInt) ⟨u.isUnit, by simpa [mul_comm] using hβ⟩
    exact h2.trans h1.symm
  simp [hu1]

/-- The finite set of primary Gaussian integers of norm `N`. -/
noncomputable def primaryNormSet (N : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))).filter
    (fun α => IsPrimary α ∧ α.norm = (N : ℤ))

theorem mem_primaryNormSet {N : ℕ} {α : GaussianInt} :
    α ∈ primaryNormSet N ↔ IsPrimary α ∧ α.norm = (N : ℤ) := by
  simp only [primaryNormSet, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hp, hn⟩
    refine ⟨⟨(α.re, α.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by cases α; rfl⟩, hp, hn⟩
    all_goals
      have hsq : α.re ^ 2 + α.im ^ 2 = (N : ℤ) := by
        rw [← hn]; change _ = α.re * α.re - (-1) * α.im * α.im; ring
      nlinarith

/-- The Gaussian-integer theta coefficient `cTheta N = ∑_{α primary, N(α) = N} Re(α)`. -/
noncomputable def cTheta (N : ℕ) : ℤ :=
  ∑ α ∈ primaryNormSet N, α.re

theorem sum_im_primaryNormSet (N : ℕ) : ∑ α ∈ primaryNormSet N, α.im = 0 := by
  have hneg : ∑ α ∈ primaryNormSet N, α.im = - ∑ α ∈ primaryNormSet N, α.im := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun α _ => star α) ?_ ?_ ?_ ?_
    · intro α hα
      rw [mem_primaryNormSet] at hα ⊢
      exact ⟨isPrimary_star hα.1, by rw [Zsqrtd.norm_conj, hα.2]⟩
    · intro α₁ _ α₂ _ h; exact star_injective h
    · intro β hβ
      refine ⟨star β, ?_, star_star β⟩
      rw [mem_primaryNormSet] at hβ ⊢
      exact ⟨isPrimary_star hβ.1, by rw [Zsqrtd.norm_conj, hβ.2]⟩
    · intro α _; change α.im = -(-α.im); ring
  omega

theorem cTheta_one : cTheta 1 = 1 := by
  have hset : primaryNormSet 1 = {1} := by
    ext α
    rw [mem_primaryNormSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hn⟩
      have hu : IsUnit α := (Zsqrtd.norm_eq_one_iff' (by decide) α).mp hn
      exact primary_eq_of_associated hp isPrimary_one ⟨hu.unit⁻¹, by simp⟩
    · rintro rfl; exact ⟨isPrimary_one, by decide⟩
  simp [cTheta, hset]

theorem cTheta_even {N : ℕ} (h2 : 2 ∣ N) : cTheta N = 0 := by
  have hempty : primaryNormSet N = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro α hα
    rw [mem_primaryNormSet] at hα
    have hsq : α.re ^ 2 + α.im ^ 2 = (N : ℤ) := by
      rw [← hα.2]; change _ = α.re * α.re - (-1) * α.im * α.im; ring
    have hodd : (α.re ^ 2 + α.im ^ 2) % 2 = 1 := by
      simp [pow_two, Int.add_emod, Int.mul_emod, hα.1.1, hα.1.2.1]
    obtain ⟨k, rfl⟩ := h2
    omega
  simp [cTheta, hempty]

theorem gaussianInt_norm_nonneg (z : GaussianInt) : 0 ≤ z.norm := by
  change 0 ≤ z.re * z.re - (-1) * z.im * z.im
  nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

theorem gaussianInt_norm_pow (z : GaussianInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

theorem isCoprime_of_dvd_of_dvd {R : Type*} [CommRing R] {a b c d : R}
    (h1 : a ∣ c) (h2 : b ∣ d) (h : IsCoprime c d) : IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨x, rfl⟩ := h1
  obtain ⟨y, rfl⟩ := h2
  exact ⟨u * x, v * y, by linear_combination huv⟩

theorem int_pow_emod_two {x : ℤ} (hx : x % 2 = 1) (k : ℕ) : (x ^ k) % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hx]; norm_num

/-- Multiplicativity of `cTheta` on coprime `m, n`. -/
theorem cTheta_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    cTheta (m * n) = cTheta m * cTheta n := by
  by_cases hm2 : 2 ∣ m
  · rw [cTheta_even (dvd_mul_of_dvd_left hm2 n), cTheta_even hm2, zero_mul]
  by_cases hn2 : 2 ∣ n
  · rw [cTheta_even (dvd_mul_of_dvd_right hn2 m), cTheta_even hn2, mul_zero]
  have hm_odd : (m : ℤ) % 2 = 1 := by omega
  have hn_odd : (n : ℤ) % 2 = 1 := by omega
  -- Bijection `(primaryNormSet m) ×ˢ (primaryNormSet n) → primaryNormSet (m * n)` via `(α, β) ↦ α * β`.
  have hbij : ∑ γ ∈ primaryNormSet (m * n), γ.re =
      ∑ p ∈ primaryNormSet m ×ˢ primaryNormSet n, (p.1 * p.2).re := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · rintro ⟨α, β⟩ hp
      rw [Finset.mem_product, mem_primaryNormSet, mem_primaryNormSet] at hp
      rw [mem_primaryNormSet]
      exact ⟨isPrimary_mul hp.1.1 hp.2.1, by rw [Zsqrtd.norm_mul, hp.1.2, hp.2.2]; push_cast; rfl⟩
    · rintro ⟨α₁, β₁⟩ h1 ⟨α₂, β₂⟩ h2 heq
      rw [Finset.mem_product, mem_primaryNormSet, mem_primaryNormSet] at h1 h2
      -- Show `α₁ ∣ α₂` using coprimality of `m` and `n`!
      have hα1_dvd_m : α₁ ∣ (m : GaussianInt) := by
        refine ⟨star α₁, ?_⟩
        rw [← Zsqrtd.norm_eq_mul_conj, h1.1.2]; simp
      have hβ2_dvd_n : β₂ ∣ (n : GaussianInt) := by
        refine ⟨star β₂, ?_⟩
        rw [← Zsqrtd.norm_eq_mul_conj, h2.2.2]; simp
      have hcop_mn : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
        obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
        refine ⟨(a : GaussianInt), (b : GaussianInt), ?_⟩
        exact_mod_cast hab
      have hcop_ab : IsCoprime α₁ β₂ :=
        isCoprime_of_dvd_of_dvd hα1_dvd_m hβ2_dvd_n hcop_mn
      have hα1_dvd_α2 : α₁ ∣ α₂ :=
        hcop_ab.dvd_of_dvd_mul_right ⟨β₁, by linear_combination -heq⟩
      have hα2_dvd_α1 : α₂ ∣ α₁ := by
        have hα2_dvd_m : α₂ ∣ (m : GaussianInt) := by
          refine ⟨star α₂, ?_⟩; rw [← Zsqrtd.norm_eq_mul_conj, h2.1.2]; simp
        have hβ1_dvd_n : β₁ ∣ (n : GaussianInt) := by
          refine ⟨star β₁, ?_⟩; rw [← Zsqrtd.norm_eq_mul_conj, h1.2.2]; simp
        exact (isCoprime_of_dvd_of_dvd hα2_dvd_m hβ1_dvd_n hcop_mn).dvd_of_dvd_mul_right
          ⟨β₂, by linear_combination heq⟩
      have hα_eq : α₁ = α₂ :=
        primary_eq_of_associated h1.1.1 h2.1.1 (associated_of_dvd_dvd hα1_dvd_α2 hα2_dvd_α1)
      have hα1_ne : α₁ ≠ 0 := by
        intro h0; subst h0; simp at h1; omega
      have hβ_eq : β₁ = β₂ := mul_left_cancel₀ hα1_ne (by simpa [hα_eq] using heq)
      exact Prod.ext hα_eq hβ_eq
    · intro γ hγ
      rw [mem_primaryNormSet] at hγ
      let g : GaussianInt := EuclideanDomain.gcd γ (m : GaussianInt)
      have hg_dvd_γ : g ∣ γ := EuclideanDomain.gcd_dvd_left γ (m : GaussianInt)
      have hg_dvd_m : g ∣ (m : GaussianInt) := EuclideanDomain.gcd_dvd_right γ (m : GaussianInt)
      have hgn_dvd_m : g.norm ∣ (m : ℤ) := by
        have h1 : g.norm ∣ γ.norm := by
          obtain ⟨q, hq⟩ := hg_dvd_γ; exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
        have h2 : g.norm ∣ ((m : GaussianInt)).norm := by
          obtain ⟨q, hq⟩ := hg_dvd_m; exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
        rw [hγ.2] at h1
        have hm_norm : ((m : GaussianInt)).norm = (m : ℤ) ^ 2 := by
          change (m : ℤ) * (m : ℤ) - (-1) * 0 * 0 = _; ring
        rw [hm_norm] at h2
        have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have hcop_g_n : IsCoprime g.norm (n : ℤ) := by
          have : IsCoprime ((m : ℤ) ^ 2) (n : ℤ) := hcopZ.pow_left
          exact isCoprime_of_dvd_of_dvd h2 dvd_rfl this
        have hmn : g.norm ∣ (m : ℤ) * (n : ℤ) := by simpa using h1
        exact hcop_g_n.dvd_of_dvd_mul_right hmn
      have hm_dvd_gn : (m : ℤ) ∣ g.norm := by
        -- `g` is a Bezout combination `a * γ + b * m`, so `g * star g` divides `m * ...`?
        -- Easier: `m ∣ γ * star γ`, and `gcd(γ, m) = g`, so write `γ = g * γ'`, `m = g * m'` with `IsCoprime γ' m'`.
        -- Actually even simpler: `(m : GaussianInt) ∣ γ * star γ`, and `g = gcd γ m` gives `g * star g ∣ ...`?
        -- No: `IsCoprime (γ / g) (m / g)`! Since `m ∣ γ * star γ`, `m' ∣ γ' * star γ' * star g`, wait:
        -- `star g = gcd (star γ) m`, so `m ∣ γ * star γ` and `γ = g * γ'`, `star γ = star g * star γ'`.
        -- Better: Bezout identity `g = u * γ + v * m`!
        -- Then `m * star m` ... even simpler: `m ∣ (m * n) = γ * star γ`, so in `ℤ[i]`,
        -- `(m : GaussianInt) ∣ γ * star γ`. Let `γ = g * q`. Since `g = u * γ + v * m`,
        -- `m = (u * γ + v * m) * ...` wait: `(m : GaussianInt) = g * m'` where `u * q + v * m' = 1`!
        -- Then `m' ∣ m ∣ γ * star γ = g * q * star g * star q`, wait: `g * m' ∣ g * q * star g * star q`
        -- cancels `g`: `m' ∣ q * star g * star q`! Since `IsCoprime m' q`, `m' ∣ star g * star q = star γ`!
        -- Wait: `m'` ALSO divides `m = star m`, so `m' ∣ star γ` AND `m' ∣ star m`, hence `star m' ∣ γ` and `star m' ∣ m`,
        -- so `star m' ∣ gcd γ m = g`! Therefore `m' ∣ star g`, so `m = g * m' ∣ g * star g = g.norm`!!
        obtain ⟨q, hq⟩ := hg_dvd_γ
        obtain ⟨m', hm'⟩ := hg_dvd_m
        have hg0 : g ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hm'
          have hm0 : (m : ℤ) = 0 := congrArg Zsqrtd.re hm'
          omega
        have hbez : EuclideanDomain.gcdA γ (m : GaussianInt) * γ +
            EuclideanDomain.gcdB γ (m : GaussianInt) * (m : GaussianInt) = g := by
          have h := EuclideanDomain.gcd_eq_gcd_ab γ (m : GaussianInt)
          linear_combination -h
        have hcop_qm : IsCoprime q m' := by
          refine ⟨EuclideanDomain.gcdA γ (m : GaussianInt),
            EuclideanDomain.gcdB γ (m : GaussianInt), ?_⟩
          apply mul_left_cancel₀ hg0
          calc g * (EuclideanDomain.gcdA γ (m : GaussianInt) * q +
                EuclideanDomain.gcdB γ (m : GaussianInt) * m')
              = EuclideanDomain.gcdA γ (m : GaussianInt) * (g * q) +
                EuclideanDomain.gcdB γ (m : GaussianInt) * (g * m') := by ring
            _ = EuclideanDomain.gcdA γ (m : GaussianInt) * γ +
                EuclideanDomain.gcdB γ (m : GaussianInt) * (m : GaussianInt) := by rw [← hq, ← hm']
            _ = g * 1 := by rw [hbez, mul_one]
        have hm_dvd_γs : (m : GaussianInt) ∣ γ * star γ := by
          refine ⟨(n : GaussianInt), ?_⟩
          rw [← Zsqrtd.norm_eq_mul_conj, hγ.2]; push_cast; rfl
        have hm'_dvd : m' ∣ q * star γ := by
          obtain ⟨t, ht⟩ := hm_dvd_γs
          refine ⟨t, ?_⟩
          apply mul_left_cancel₀ hg0
          calc g * (q * star γ) = (g * q) * star γ := by ring
            _ = γ * star γ := by rw [← hq]
            _ = (m : GaussianInt) * t := ht
            _ = g * (m' * t) := by rw [hm', mul_assoc]
        have hm'_dvd_sγ : m' ∣ star γ := hcop_qm.symm.dvd_of_dvd_mul_left hm'_dvd
        have hsm'_dvd_γ : star m' ∣ γ := by
          obtain ⟨t, ht⟩ := hm'_dvd_sγ
          refine ⟨star t, ?_⟩
          have := congrArg star ht
          simpa [star_mul, star_star, mul_comm] using this
        have hsm'_dvd_m : star m' ∣ (m : GaussianInt) := by
          refine ⟨star g, ?_⟩
          have := congrArg star hm'
          have hsm : star (m : GaussianInt) = (m : GaussianInt) := by
            ext <;> simp
          rw [hsm, star_mul] at this
          exact this
        have hsm'_dvd_g : star m' ∣ g := EuclideanDomain.dvd_gcd hsm'_dvd_γ hsm'_dvd_m
        have hm'_dvd_sg : m' ∣ star g := by
          obtain ⟨t, ht⟩ := hsm'_dvd_g
          refine ⟨star t, ?_⟩
          have := congrArg star ht
          simpa [star_mul, star_star, mul_comm] using this
        have hm_dvd_gnG : (m : GaussianInt) ∣ (g.norm : GaussianInt) := by
          rw [Zsqrtd.norm_eq_mul_conj, hm']
          exact mul_dvd_mul_left g hm'_dvd_sg
        obtain ⟨t, ht⟩ := hm_dvd_gnG
        refine ⟨t.re, ?_⟩
        have := congrArg Zsqrtd.re ht
        simpa using this
      have hgn_nonneg : 0 ≤ g.norm := gaussianInt_norm_nonneg g
      have hgn_pos : 0 < g.norm := by
        by_contra hle; push Not at hle
        have h0 : g.norm = 0 := by omega
        have hsq : g.re * g.re + g.im * g.im = 0 := by
          change g.re * g.re - (-1) * g.im * g.im = 0 at h0; linarith
        have hre0 : g.re = 0 := by nlinarith [mul_self_nonneg g.im]
        have him0 : g.im = 0 := by nlinarith [mul_self_nonneg g.re]
        have hg0 : g = 0 := by cases g; simp_all
        obtain ⟨t, ht⟩ := hg_dvd_m
        rw [hg0, zero_mul] at ht
        have : (m : ℤ) = 0 := congrArg Zsqrtd.re ht
        omega
      have hgn_eq : g.norm = (m : ℤ) := by
        have h1 := Int.le_of_dvd (by omega) hgn_dvd_m
        have h2 := Int.le_of_dvd hgn_pos hm_dvd_gn
        omega
      obtain ⟨ε, ⟨hεu, hεp⟩, _⟩ := existsUnique_primary_unit (α := g) (by rw [hgn_eq]; exact hm_odd)
      obtain ⟨u, rfl⟩ := hεu
      let α : GaussianInt := (u : GaussianInt) * g
      have hα_norm : α.norm = (m : ℤ) := by
        rw [Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit, one_mul, hgn_eq]
      obtain ⟨q, hq⟩ := hg_dvd_γ
      let β : GaussianInt := ((u⁻¹ : GaussianIntˣ) : GaussianInt) * q
      have hαβ : α * β = γ := by
        dsimp only [α, β]
        have hε_inv : (u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
          exact_mod_cast u.mul_inv
        calc ((u : GaussianInt) * g) * (((u⁻¹ : GaussianIntˣ) : GaussianInt) * q)
            = ((u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt)) * (g * q) := by ring
          _ = 1 * γ := by rw [hε_inv, ← hq]
          _ = γ := one_mul γ
      have hβ_norm : β.norm = (n : ℤ) := by
        have h1 : α.norm * β.norm = (m : ℤ) * (n : ℤ) := by
          rw [← Zsqrtd.norm_mul, hαβ, hγ.2]; push_cast; rfl
        rw [hα_norm] at h1
        have hm0 : (m : ℤ) ≠ 0 := by omega
        exact mul_left_cancel₀ hm0 h1
      have hβ_prim : IsPrimary β := by
        obtain ⟨δ, ⟨hδu, hδp⟩, _⟩ := existsUnique_primary_unit (α := β) (by rw [hβ_norm]; exact hn_odd)
        have hγ' : IsPrimary (δ * γ) := by
          rw [← hαβ, show δ * (α * β) = α * (δ * β) by ring]
          exact isPrimary_mul hεp hδp
        have hass : Associated γ (δ * γ) := ⟨hδu.unit, mul_comm γ δ⟩
        have hδγ : γ = δ * γ := primary_eq_of_associated hγ.1 hγ' hass
        have hγ0 : γ ≠ 0 := by
          intro h0; rw [h0] at hγ; simp at hγ; omega
        have hδ1 : δ = 1 := by
          have : (δ - 1) * γ = 0 := by linear_combination -hδγ
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hγ0)
        simpa [hδ1] using hδp
      refine ⟨(α, β), ?_, hαβ⟩
      rw [Finset.mem_product, mem_primaryNormSet, mem_primaryNormSet]
      exact ⟨⟨hεp, hα_norm⟩, ⟨hβ_prim, hβ_norm⟩⟩
    · intro p _; rfl
  rw [cTheta, cTheta, cTheta, hbij, Finset.sum_product]
  have hre : ∀ α β : GaussianInt, (α * β).re = α.re * β.re - α.im * β.im := by
    intro α β; change α.re * β.re + (-1) * α.im * β.im = _; ring
  simp_rw [hre, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_im_primaryNormSet, mul_zero, sub_zero]

/-- For `p ≡ 3 (mod 4)` prime, `p` is irreducible in `ℤ[i]`. -/
theorem prime_mod4_three_irreducible {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    Irreducible (p : GaussianInt) := by
  have hp_norm : ((p : GaussianInt)).norm = (p : ℤ) ^ 2 := by
    change (p : ℤ) * (p : ℤ) - (-1) * 0 * 0 = _; ring
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (Zsqrtd.norm_eq_one_iff' (by decide) (p : GaussianInt)).mpr hu
    rw [hp_norm] at h1
    have : (p : ℤ) ≥ 2 := by exact_mod_cast hp.two_le
    nlinarith
  · have hn : a.norm * b.norm = (p : ℤ) ^ 2 := by
      rw [← Zsqrtd.norm_mul, ← hab, hp_norm]
    have ha0 : 0 ≤ a.norm := gaussianInt_norm_nonneg a
    have hb0 : 0 ≤ b.norm := gaussianInt_norm_nonneg b
    have hna : a.norm.natAbs ∣ p ^ 2 := by
      refine ⟨b.norm.natAbs, ?_⟩
      zify [Int.natAbs_of_nonneg ha0, Int.natAbs_of_nonneg hb0]
      exact hn.symm
    obtain ⟨k, hk, hka⟩ := (Nat.dvd_prime_pow hp).mp hna
    interval_cases k
    · left
      rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
      have : a.norm = (a.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg ha0).symm
      rw [this, hka]; rfl
    · exfalso
      have hap : a.re ^ 2 + a.im ^ 2 = (p : ℤ) := by
        have h1 : a.norm = (a.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg ha0).symm
        have : a.norm = (p : ℤ) := by rw [h1, hka]; simp
        rw [← this]; change _ = a.re * a.re - (-1) * a.im * a.im; ring
      have hsq4 : ∀ x : ℤ, (x ^ 2) % 4 = 0 ∨ (x ^ 2) % 4 = 1 := by
        intro x
        have h := Int.emod_nonneg x (by norm_num : (4 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 4)
        rw [pow_two, Int.mul_emod]
        generalize x % 4 = r at h hlt ⊢
        interval_cases r <;> decide
      rcases hsq4 a.re with h1 | h1 <;> rcases hsq4 a.im with h2 | h2 <;> omega
    · right
      rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
      have h1 : a.norm = (a.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg ha0).symm
      have ha_eq : a.norm = (p : ℤ) ^ 2 := by rw [h1, hka]; push_cast; rfl
      have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [ha_eq] at hn
      exact mul_left_cancel₀ hp2 (by simpa using hn)

/-- `cTheta (p ^ k)` for prime `p ≡ 3 (mod 4)`. -/
theorem cTheta_prime_pow_mod4_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (k : ℕ) :
    cTheta (p ^ k) = if Even k then (-(p : ℤ)) ^ (k / 2) else 0 := by
  have hirr : Irreducible (p : GaussianInt) := prime_mod4_three_irreducible hp hp4
  have hprime : Prime (p : GaussianInt) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hstep : ∀ (j : ℕ) (α : GaussianInt), IsPrimary α → α.norm = (p : ℤ) ^ j →
      Even j ∧ α = (-(p : GaussianInt)) ^ (j / 2) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro α hα hn
      rcases j with _ | _ | j
      · refine ⟨Even.zero, ?_⟩
        have hu : IsUnit α := (Zsqrtd.norm_eq_one_iff' (by decide) α).mp (by simpa using hn)
        simpa using primary_eq_of_associated hα isPrimary_one ⟨hu.unit⁻¹, by simp⟩
      · exfalso
        have hp_dvd_norm : (p : GaussianInt) ∣ α * star α := by
          rw [← Zsqrtd.norm_eq_mul_conj, hn]; simp
        rcases hprime.dvd_or_dvd hp_dvd_norm with h1 | h1
        · obtain ⟨q, rfl⟩ := h1
          have hqn : (p : ℤ) ^ 2 * q.norm = (p : ℤ) := by
            rw [Zsqrtd.norm_mul] at hn
            have hp_norm : ((p : GaussianInt)).norm = (p : ℤ) ^ 2 := by
              change (p : ℤ) * (p : ℤ) - (-1) * 0 * 0 = _; ring
            rw [hp_norm] at hn; simpa using hn
          have hq0 : 0 ≤ q.norm := gaussianInt_norm_nonneg q
          have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
          have hq1 : 1 ≤ q.norm := by
            by_contra hlt; push Not at hlt
            have hq_zero : q.norm = 0 := by omega
            rw [hq_zero, mul_zero] at hqn; omega
          nlinarith
        · obtain ⟨q, hq⟩ := h1
          have hqn : (p : ℤ) ^ 2 * q.norm = (p : ℤ) := by
            have := congrArg Zsqrtd.norm hq
            rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul] at this
            have hp_norm : ((p : GaussianInt)).norm = (p : ℤ) ^ 2 := by
              change (p : ℤ) * (p : ℤ) - (-1) * 0 * 0 = _; ring
            rw [hp_norm, hn] at this; simpa using this.symm
          have hq0 : 0 ≤ q.norm := gaussianInt_norm_nonneg q
          have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
          have hq1 : 1 ≤ q.norm := by
            by_contra hlt; push Not at hlt
            have hq_zero : q.norm = 0 := by omega
            rw [hq_zero, mul_zero] at hqn; omega
          nlinarith
      · have hp_dvd_norm : (p : GaussianInt) ∣ α * star α := by
          rw [← Zsqrtd.norm_eq_mul_conj, hn]
          refine ⟨(p : GaussianInt) ^ (j + 1), ?_⟩
          rw [← pow_succ']; push_cast; rfl
        have hp_dvd_α : (p : GaussianInt) ∣ α := by
          rcases hprime.dvd_or_dvd hp_dvd_norm with h1 | h1
          · exact h1
          · obtain ⟨q, hq⟩ := h1
            refine ⟨star q, ?_⟩
            have := congrArg star hq
            have hsp : star (p : GaussianInt) = (p : GaussianInt) := by ext <;> simp
            simpa [star_mul, hsp, mul_comm] using this
        obtain ⟨q, hq⟩ := hp_dvd_α
        let β : GaussianInt := -q
        have hα_eq : α = -(p : GaussianInt) * β := by simp [β, hq]
        have hβ_norm : β.norm = (p : ℤ) ^ j := by
          have hp_norm : (-(p : GaussianInt)).norm = (p : ℤ) ^ 2 := by
            change (-(p : ℤ)) * (-(p : ℤ)) - (-1) * 0 * 0 = _; ring
          rw [hα_eq, Zsqrtd.norm_mul, hp_norm] at hn
          have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
          have : (p : ℤ) ^ (j + 2) = (p : ℤ) ^ 2 * (p : ℤ) ^ j := by ring
          rw [this] at hn
          exact mul_left_cancel₀ hp2 hn
        have hnp_prim : IsPrimary (-(p : GaussianInt)) := by
          change (-(p : ℤ)) % 2 = 1 ∧ (-(0 : ℤ)) % 2 = 0 ∧ (-(p : ℤ) + -(0 : ℤ)) % 4 = 1
          omega
        have hβ_odd : β.norm % 2 = 1 := by
          rw [hβ_norm]; exact int_pow_emod_two (by omega) j
        obtain ⟨ε, ⟨hεu, hεp⟩, _⟩ := existsUnique_primary_unit hβ_odd
        have hεα_prim : IsPrimary (ε * α) := by
          rw [hα_eq, show ε * (-(p : GaussianInt) * β) = -(p : GaussianInt) * (ε * β) by ring]
          exact isPrimary_mul hnp_prim hεp
        have hε1 : ε = 1 := by
          have h1 := primary_eq_of_associated hα hεα_prim ⟨hεu.unit, mul_comm α ε⟩
          have hα0 : α ≠ 0 := by
            intro h0; rw [h0] at hn; simp at hn
            exact (pow_ne_zero (j + 2) (Nat.cast_ne_zero.mpr hp.ne_zero)) hn.symm
          have : (ε - 1) * α = 0 := by linear_combination -h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hα0)
        have hβ_prim : IsPrimary β := by simpa [hε1] using hεp
        obtain ⟨heven, hβ_eq⟩ := ih j (by omega) β hβ_prim hβ_norm
        refine ⟨by simpa [Nat.even_add] using heven, ?_⟩
        rw [hα_eq, hβ_eq, show (j + 2) / 2 = j / 2 + 1 by omega, pow_succ']
  split_ifs with hev
  · have hnp_prim : IsPrimary (-(p : GaussianInt)) := by
      change (-(p : ℤ)) % 2 = 1 ∧ (-(0 : ℤ)) % 2 = 0 ∧ (-(p : ℤ) + -(0 : ℤ)) % 4 = 1
      omega
    have hpow_prim : ∀ r : ℕ, IsPrimary ((-(p : GaussianInt)) ^ r) := by
      intro r
      induction r with
      | zero => simpa using isPrimary_one
      | succ r ih => rw [pow_succ]; exact isPrimary_mul ih hnp_prim
    have hset : primaryNormSet (p ^ k) = {(-(p : GaussianInt)) ^ (k / 2)} := by
      ext α
      rw [mem_primaryNormSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hα, hn⟩
        exact (hstep k α hα (by simpa using hn)).2
      · rintro rfl
        refine ⟨hpow_prim (k / 2), ?_⟩
        rw [gaussianInt_norm_pow]
        have hp_norm : (-(p : GaussianInt)).norm = (p : ℤ) ^ 2 := by
          change (-(p : ℤ)) * (-(p : ℤ)) - (-1) * 0 * 0 = _; ring
        rw [hp_norm, ← pow_mul]
        obtain ⟨r, rfl⟩ := hev
        have : 2 * ((r + r) / 2) = r + r := by omega
        rw [this]; push_cast; rfl
    rw [cTheta, hset, Finset.sum_singleton]
    have hre_pow : ∀ r : ℕ, ((-(p : GaussianInt)) ^ r).re = (-(p : ℤ)) ^ r := by
      intro r
      have hcast : (-(p : GaussianInt)) ^ r = (((-(p : ℤ)) ^ r : ℤ) : GaussianInt) := by
        push_cast; rfl
      rw [hcast]; rfl
    exact hre_pow (k / 2)
  · have hempty : primaryNormSet (p ^ k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      rw [mem_primaryNormSet] at hα
      exact hev (hstep k α hα.1 (by simpa using hα.2)).1
    simp [cTheta, hempty]

/-! ### Part 4: Gauss's 1814 theorem for `p ≡ 1 (mod 4)` via Jacobi sums -/

/-- Existence of a quartic character `χ₄ : ZMod p → ℤ[i]` for prime `p ≡ 1 (mod 4)`. -/
theorem exists_quartic_char {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∃ χ₄ : ZMod p → GaussianInt,
      χ₄ 0 = 0 ∧
      (∀ x y : ZMod p, χ₄ (x * y) = χ₄ x * χ₄ y) ∧
      (∀ x : ZMod p, x ≠ 0 → χ₄ x = 1 ∨ χ₄ x = -1 ∨ χ₄ x = ⟨0, 1⟩ ∨ χ₄ x = ⟨0, -1⟩) ∧
      (∀ x : ZMod p, χ₄ x ^ 2 = (legendreSym p (x.val : ℤ) : GaussianInt)) ∧
      (∃ x : ZMod p, χ₄ x = ⟨0, 1⟩) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  -- Define `χ₄` on units via `g ^ k ↦ i ^ k`.
  have hdlog : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u := fun u => by
    have hmem : u ∈ Subgroup.zpowers g := hg u
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    let r : ℕ := (m % (p - 1 : ℤ)).toNat
    refine ⟨r, ?_⟩
    have hr : (r : ℤ) = m % (p - 1 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
    have hdiv : m = (p - 1 : ℤ) * (m / (p - 1 : ℤ)) + r := by
      rw [hr]; exact (Int.mul_ediv_add_emod m (p - 1 : ℤ)).symm
    rw [← hm, hdiv, zpow_add, zpow_mul, show (p - 1 : ℤ) = ((orderOf g : ℕ) : ℤ) by omega,
      zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
  classical
  let iG : GaussianInt := ⟨0, 1⟩
  have hi4 : iG ^ 4 = 1 := by decide
  have hpow_eq : ∀ a b : ℕ, g ^ a = g ^ b → iG ^ a = iG ^ b := by
    intro a b hab
    have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    have h4dvd : 4 ∣ orderOf g := by rw [hord]; omega
    have hmod4 : a % 4 = b % 4 := by
      have : a ≡ b [MOD 4] := hmod.of_dvd h4dvd
      exact this
    rw [← Nat.div_add_mod a 4, ← Nat.div_add_mod b 4, pow_add, pow_add, pow_mul, pow_mul,
      hi4, one_pow, one_pow, one_mul, one_mul, hmod4]
  let χ₄ : ZMod p → GaussianInt := fun x =>
    if hx : x = 0 then 0 else iG ^ (hdlog (Units.mk0 x hx)).choose
  have hχ_pow : ∀ k : ℕ, χ₄ ((g ^ k : (ZMod p)ˣ) : ZMod p) = iG ^ k := by
    intro k
    have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    simp only [χ₄, dif_neg hne]
    apply hpow_eq
    have h1 := (hdlog (Units.mk0 _ hne)).choose_spec
    exact h1.trans (Units.ext rfl)
  have hmul : ∀ x y : ZMod p, χ₄ (x * y) = χ₄ x * χ₄ y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [χ₄]
    by_cases hy : y = 0
    · subst hy; simp [χ₄]
    obtain ⟨a, ha⟩ := hdlog (Units.mk0 x hx)
    obtain ⟨b, hb⟩ := hdlog (Units.mk0 y hy)
    have hx' : x = ((g ^ a : (ZMod p)ˣ) : ZMod p) := by
      simpa using (congrArg Units.val ha).symm
    have hy' : y = ((g ^ b : (ZMod p)ˣ) : ZMod p) := by
      simpa using (congrArg Units.val hb).symm
    rw [hx', hy', ← Units.val_mul, ← pow_add, hχ_pow (a + b), hχ_pow a, hχ_pow b, pow_add]
  have hvals : ∀ x : ZMod p, x ≠ 0 → χ₄ x = 1 ∨ χ₄ x = -1 ∨ χ₄ x = iG ∨ χ₄ x = ⟨0, -1⟩ := by
    intro x hx
    obtain ⟨a, ha⟩ := hdlog (Units.mk0 x hx)
    have hx' : x = ((g ^ a : (ZMod p)ˣ) : ZMod p) := by simpa using (congrArg Units.val ha).symm
    rw [hx', hχ_pow a, ← Nat.div_add_mod a 4, pow_add, pow_mul, hi4, one_pow, one_mul]
    have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
    interval_cases (a % 4) <;> decide
  have hsq : ∀ x : ZMod p, χ₄ x ^ 2 = (legendreSym p (x.val : ℤ) : GaussianInt) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [χ₄]
    obtain ⟨a, ha⟩ := hdlog (Units.mk0 x hx)
    have hx' : x = ((g ^ a : (ZMod p)ˣ) : ZMod p) := by simpa using (congrArg Units.val ha).symm
    rw [hx', hχ_pow a]
    have h1 : (iG ^ a) ^ 2 = ((-1 : ℤ) ^ a : GaussianInt) := by
      rw [← pow_mul, mul_comm, pow_mul]
      have : iG ^ 2 = (-1 : GaussianInt) := by decide
      rw [this]; push_cast; rfl
    rw [h1]
    have hcast : ((x.val : ℤ) : ZMod p) = x := by simp
    by_cases hev : Even a
    · obtain ⟨r, rfl⟩ := hev
      have hsqx : IsSquare x := ⟨((g ^ r : (ZMod p)ˣ) : ZMod p), by
        rw [hx', ← Units.val_mul, ← pow_add]⟩
      have hleg : legendreSym p (x.val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff p (by rwa [hcast]), hcast]; exact hsqx
      rw [← hx', hleg, ← Int.cast_pow, Even.neg_one_pow ⟨r, rfl⟩]
    · have hnsqx : ¬ IsSquare x := by
        rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => hx (by rw [hr, h0, mul_zero])
        obtain ⟨b, hb⟩ := hdlog (Units.mk0 r hr0)
        have hr' : r = ((g ^ b : (ZMod p)ˣ) : ZMod p) := by simpa using (congrArg Units.val hb).symm
        have heq_u : g ^ a = g ^ (b + b) := Units.ext (by
          rw [← hx', hr, hr', ← Units.val_mul, ← pow_add])
        have hmod := pow_eq_pow_iff_modEq.mp heq_u
        have h2dvd : 2 ∣ orderOf g := by rw [hord]; omega
        have hmod2 : a % 2 = (b + b) % 2 := hmod.of_dvd h2dvd
        exact hev (Nat.even_iff.mpr (by omega))
      have hleg : legendreSym p (x.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff p, hcast]; exact hnsqx
      rw [← hx', hleg, ← Int.cast_pow, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]
  refine ⟨χ₄, by simp [χ₄], hmul, hvals, hsq, ⟨(g : ZMod p), by simpa using hχ_pow 1⟩⟩

/-- Gauss's 1814 theorem: for prime `p ≡ 1 (mod 4)`, there exists a primary Gaussian integer `π`
with `π.norm = p` and `2 * π.re = p + 1 - Nat.card (E₁ mod p).Point`. -/
theorem gauss_jacobi_sum_E1 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    haveI : Fact p.Prime := ⟨hp⟩
    let E_1 : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
    ∃ π : GaussianInt, IsPrimary π ∧ π.norm = (p : ℤ) ∧
      2 * π.re = (p : ℤ) + 1 - (Nat.card E_1.toAffine.Point : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro E_1
  have hp2 : p ≠ 2 := by omega
  obtain ⟨χ₄, hχ0, hχmul, hχvals, hχsq, ⟨g, hg⟩⟩ := exists_quartic_char hp hp4
  let χ₂ : ZMod p → ℤ := fun x => legendreSym p (x.val : ℤ)
  have hχ₂_mul : ∀ x y : ZMod p, χ₂ (x * y) = χ₂ x * χ₂ y := legendreSym_zmod_mul
  have hχ₂_0 : χ₂ 0 = 0 := by simp [χ₂]
  have hχ₂_1 : χ₂ 1 = 1 := by
    have : (1 : ZMod p).val = 1 := ZMod.val_one p
    dsimp only [χ₂]
    rw [this]; simp [legendreSym.at_one]
  have hχ₂_neg1 : χ₂ (-1) = 1 := by
    have hcast : χ₂ (-1) = legendreSym p (-1 : ℤ) := by
      dsimp only [χ₂]
      rw [legendreSym.mod p ((-1 : ZMod p).val : ℤ), legendreSym.mod p (-1 : ℤ)]
      congr 1
      have : (((-1 : ZMod p).val : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by simp
      have hdvd : (p : ℤ) ∣ ((-1 : ZMod p).val : ℤ) - (-1 : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp this.symm
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [hcast, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp4]
  have hχ₄_1 : χ₄ 1 = 1 := by
    have h1 := hχmul 1 g
    rw [one_mul, hg] at h1
    have hi_ne : (⟨0, 1⟩ : GaussianInt) ≠ 0 := by decide
    have : (χ₄ 1 - 1) * ⟨0, 1⟩ = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi_ne)
  have hχ₄_star_mul : ∀ x : ZMod p, x ≠ 0 → χ₄ x * star (χ₄ x) = 1 := by
    intro x hx
    rcases hχvals x hx with h | h | h | h <;> rw [h] <;> decide
  have hχ₂_sq : ∀ x : ZMod p, x ≠ 0 → χ₂ x * χ₂ x = 1 := by
    intro x hx
    have h1 : (χ₂ x : GaussianInt) ^ 2 = (χ₄ x) ^ 4 := by rw [← hχsq x]; ring
    have h2 : (χ₄ x) ^ 4 = 1 := by
      rcases hχvals x hx with h | h | h | h <;> rw [h] <;> decide
    rw [h2] at h1
    have := congrArg Zsqrtd.re h1
    simpa [pow_two] using this
  -- Character sum vanishing: `∑ x, χ₄ x = 0` and `∑ x, χ₂ x = 0`.
  have hsum_χ₄ : ∑ x : ZMod p, χ₄ x = 0 := by
    have hg0 : g ≠ 0 := by intro h0; subst h0; rw [hχ0] at hg; exact (by decide : (0 : GaussianInt) ≠ ⟨0, 1⟩) hg
    have heq : ∑ x : ZMod p, χ₄ x = ⟨0, 1⟩ * ∑ x : ZMod p, χ₄ x := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft₀ g hg0)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change χ₄ (g * x) = _
      rw [hχmul, hg]
    have hne : ((⟨0, 1⟩ : GaussianInt) - 1) ≠ 0 := by decide
    have : ((⟨0, 1⟩ : GaussianInt) - 1) * ∑ x : ZMod p, χ₄ x = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp this).resolve_left hne
  have hsum_χ₂ : ∑ x : ZMod p, χ₂ x = 0 := by
    have hg0 : g ≠ 0 := by intro h0; subst h0; rw [hχ0] at hg; exact (by decide : (0 : GaussianInt) ≠ ⟨0, 1⟩) hg
    have hg2 : χ₂ g = -1 := by
      have h := hχsq g
      rw [hg] at h
      have hre := congrArg Zsqrtd.re h
      have h2 : (({ re := 0, im := 1 } : GaussianInt) ^ 2).re = -1 := by decide
      rw [h2] at hre
      exact hre.symm
    have hneg : ∑ x : ZMod p, χ₂ x = - ∑ x : ZMod p, χ₂ x := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft₀ g hg0)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change χ₂ (g * x) = _
      rw [hχ₂_mul, hg2, neg_one_mul]
    omega
  -- Define `J₀ = ∑ t, χ₄ t * χ₂ (t - 1)` and `π = -J₀`.
  let J₀ : GaussianInt := ∑ t : ZMod p, χ₄ t * (χ₂ (t - 1) : GaussianInt)
  let π : GaussianInt := -J₀
  refine ⟨π, ?_, ?_, ?_⟩
  · -- 1. `IsPrimary π` via `J₀ ≡ -p ≡ -1 (mod 2 + 2i)`!
    let S : Finset (ZMod p) := Finset.univ.erase 0 |>.erase 1
    have hJ₀_S : J₀ = ∑ t ∈ S, χ₄ t * (χ₂ (t - 1) : GaussianInt) := by
      dsimp only [J₀, S]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), hχ0, zero_mul, add_zero]
      have h1mem : (1 : ZMod p) ∈ Finset.univ.erase 0 := by simp
      rw [← Finset.sum_erase_add _ _ h1mem, sub_self, hχ₂_0, Int.cast_zero, mul_zero, add_zero]
    have hexpand : J₀ + (p : GaussianInt) =
        ∑ t ∈ S, (χ₄ t - 1) * ((χ₂ (t - 1) : GaussianInt) - 1) := by
      have hsum1 : ∑ t ∈ S, χ₄ t = -1 := by
        have h0 : ∑ t ∈ Finset.univ.erase (0 : ZMod p), χ₄ t = 0 := by
          rw [← hsum_χ₄, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), hχ0, add_zero]
        have h1mem : (1 : ZMod p) ∈ Finset.univ.erase 0 := by simp
        have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) χ₄ h1mem
        rw [h0, hχ₄_1] at h1
        linear_combination h1
      have hsum2 : ∑ t ∈ S, (χ₂ (t - 1) : GaussianInt) = -1 := by
        have hshift : ∑ t : ZMod p, χ₂ (t - 1) = 0 := by
          simpa [Equiv.subRight_apply] using (Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) χ₂).trans hsum_χ₂
        have h0 : ∑ t ∈ Finset.univ.erase (0 : ZMod p), χ₂ (t - 1) = -1 := by
          have := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) (fun t => χ₂ (t - 1))
            (Finset.mem_univ (0 : ZMod p))
          rw [hshift, zero_sub, hχ₂_neg1] at this
          omega
        have h1mem : (1 : ZMod p) ∈ Finset.univ.erase 0 := by simp
        have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) (fun t => χ₂ (t - 1)) h1mem
        rw [h0, sub_self, hχ₂_0, add_zero] at h1
        exact_mod_cast h1
      have hcardS : (S.card : GaussianInt) = (p : GaussianInt) - 2 := by
        have h1mem : (1 : ZMod p) ∈ Finset.univ.erase 0 := by simp
        have hc : S.card = p - 2 := by
          dsimp only [S]
          rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card]; omega
        rw [hc]
        have hp2' : 2 ≤ p := hp.two_le
        push_cast [Nat.cast_sub hp2']; rfl
      have halg : ∑ t ∈ S, (χ₄ t - 1) * ((χ₂ (t - 1) : GaussianInt) - 1) =
          (∑ t ∈ S, χ₄ t * (χ₂ (t - 1) : GaussianInt)) - (∑ t ∈ S, χ₄ t) -
            (∑ t ∈ S, (χ₂ (t - 1) : GaussianInt)) + (S.card : GaussianInt) := by
        have : ∀ t ∈ S, (χ₄ t - 1) * ((χ₂ (t - 1) : GaussianInt) - 1) =
            χ₄ t * (χ₂ (t - 1) : GaussianInt) - χ₄ t - (χ₂ (t - 1) : GaussianInt) + 1 :=
          fun t _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [halg, ← hJ₀_S, hsum1, hsum2, hcardS]
      ring
    -- Every term `(χ₄ t - 1) * (χ₂ (t - 1) - 1)` is divisible by `2 + 2i`!
    have hdvd_term : ∀ t ∈ S, (⟨2, 2⟩ : GaussianInt) ∣ (χ₄ t - 1) * ((χ₂ (t - 1) : GaussianInt) - 1) := by
      intro t ht
      have ht0 : t ≠ 0 := fun h0 => by simp [S, h0] at ht
      have ht1 : t - 1 ≠ 0 := fun h1 => by
        have : t = 1 := sub_eq_zero.mp h1
        simp [S, this] at ht
      have h2_cases : χ₂ (t - 1) = 1 ∨ χ₂ (t - 1) = -1 := by
        have hsq := hχ₂_sq (t - 1) ht1
        have : (χ₂ (t - 1) - 1) * (χ₂ (t - 1) + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp this with h1 | h2
        · left; omega
        · right; omega
      rcases h2_cases with h2 | h2
      · rw [h2]; simp
      · rw [h2]
        rcases hχvals t ht0 with h4 | h4 | h4 | h4 <;> rw [h4]
        · simp
        · exact ⟨⟨1, -1⟩, by decide⟩
        · exact ⟨⟨0, -1⟩, by decide⟩
        · exact ⟨⟨1, 0⟩, by decide⟩
    have hdvd_sum : (⟨2, 2⟩ : GaussianInt) ∣ J₀ + (p : GaussianInt) := by
      rw [hexpand]; exact Finset.dvd_sum hdvd_term
    obtain ⟨q, hq⟩ := hdvd_sum
    have hre : π.re = (p : ℤ) - 2 * q.re + 2 * q.im := by
      have := congrArg Zsqrtd.re hq
      change J₀.re + (p : ℤ) = 2 * q.re + (-1) * 2 * q.im at this
      change -J₀.re = _
      linarith
    have him : π.im = -(2 * q.re + 2 * q.im) := by
      have := congrArg Zsqrtd.im hq
      change J₀.im + 0 = 2 * q.im + 2 * q.re at this
      change -J₀.im = _
      linarith
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · -- 2. `π.norm = p` via `J₀ * star J₀ = p`!
    have hJnorm : J₀ * star J₀ = (p : GaussianInt) := by
      have hstar : star J₀ = ∑ s : ZMod p, star (χ₄ s) * (χ₂ (s - 1) : GaussianInt) := by
        dsimp only [J₀]
        rw [star_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [star_mul, mul_comm, show star (χ₂ (s - 1) : GaussianInt) = (χ₂ (s - 1) : GaussianInt) from by ext <;> simp]
      rw [hstar, Finset.sum_mul_sum]
      -- Swap to outer sum over `u = t * s⁻¹` (handling `s = 0` separately since `χ₄ 0 = 0`).
      have hsplit : ∑ t : ZMod p, ∑ s : ZMod p,
          (χ₄ t * (χ₂ (t - 1) : GaussianInt)) * (star (χ₄ s) * (χ₂ (s - 1) : GaussianInt)) =
          ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ u : ZMod p,
            χ₄ u * (χ₂ (u * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) := by
        rw [Finset.sum_comm]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
        have h0 : ∑ t : ZMod p, (χ₄ t * (χ₂ (t - 1) : GaussianInt)) *
            (star (χ₄ 0) * (χ₂ (0 - 1) : GaussianInt)) = 0 := by simp [hχ0]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs0)]
        refine Finset.sum_congr rfl fun u _ => ?_
        change (χ₄ (u * s) * (χ₂ (u * s - 1) : GaussianInt)) *
            (star (χ₄ s) * (χ₂ (s - 1) : GaussianInt)) = _
        rw [hχmul u s]
        calc (χ₄ u * χ₄ s * (χ₂ (u * s - 1) : GaussianInt)) *
              (star (χ₄ s) * (χ₂ (s - 1) : GaussianInt))
            = χ₄ u * (χ₄ s * star (χ₄ s)) * (χ₂ (u * s - 1) : GaussianInt) *
                (χ₂ (s - 1) : GaussianInt) := by ring
          _ = χ₄ u * (χ₂ (u * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) := by
              rw [hχ₄_star_mul s hs0, mul_one]
      rw [hsplit, Finset.sum_comm]
      -- Inner sum over `s ≠ 0` of `χ₂ (u * s - 1) * χ₂ (s - 1)`:
      -- For `u = 1`: `∑_{s ≠ 0} χ₂(s - 1)^2 = p - 2` (since `s = 1` gives 0, others give 1).
      -- For `u = 0`: `χ₄ 0 = 0`, term is 0.
      -- For `u ≠ 0, 1`: `∑_{s} χ₂(u s - 1) χ₂(s - 1) = -χ₂(u)`? Wait:
      -- `s = 0` term is `χ₂(-1) χ₂(-1) = 1`, so `∑_{s ≠ 0} = (∑_s χ₂((u s - 1)(s - 1))) - 1`!
      -- Let's evaluate `∑_{s ≠ 1} χ₂((u s - 1) / (s - 1))` = `∑_{s ≠ 1} χ₂(u + (u - 1) / (s - 1))`!
      -- As `s` runs over `ZMod p \ {1}`, `w = u + (u - 1) / (s - 1)` runs over `ZMod p \ {u}`!
      -- So `∑_{s ≠ 1} χ₂(w) = (∑_w χ₂(w)) - χ₂(u) = -χ₂(u)`!!
      -- Hence for `u ≠ 0, 1`: inner sum over `s ≠ 0` is `-χ₂(u) - 1`!!
      -- NOW SUM OVER `u`:
      -- `u = 1`: `χ₄(1) * (p - 2) = p - 2`
      -- `u ≠ 0, 1`: `∑_{u ≠ 0, 1} χ₄(u) * (-χ₂(u) - 1) = -∑_{u ≠ 0, 1} χ₄(u) χ₂(u) - ∑_{u ≠ 0, 1} χ₄(u)`!
      -- Since `χ₄(u) χ₂(u) = χ₄(u)^3 = star (χ₄(u))` has sum `0` over all `u` (hence `-1` over `u ≠ 0, 1`),
      -- and `χ₄(u)` has sum `-1` over `u ≠ 0, 1`,
      -- the `u ≠ 0, 1` sum is `-(-1) - (-1) = +2`!
      -- TOTAL: `(p - 2) + 2 = p`!!
      have hinner : ∀ u : ZMod p, u ≠ 0 → u ≠ 1 →
          ∑ s ∈ Finset.univ.erase (0 : ZMod p),
            (χ₂ (u * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) =
          -(χ₂ u : GaussianInt) - 1 := by
        intro u hu0 hu1
        have hfull : ∑ s : ZMod p, χ₂ (u * s - 1) * χ₂ (s - 1) = -χ₂ u := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : ZMod p)), sub_self, hχ₂_0,
            mul_zero, add_zero]
          have hrew : ∀ s ∈ Finset.univ.erase (1 : ZMod p),
              χ₂ (u * s - 1) * χ₂ (s - 1) = χ₂ (u + (u - 1) * (s - 1)⁻¹) := by
            intro s hs
            have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1
            have halg : u * s - 1 = (u + (u - 1) * (s - 1)⁻¹) * (s - 1) := by
              field_simp [hs1]; ring
            rw [halg, hχ₂_mul, mul_assoc, hχ₂_sq (s - 1) hs1, mul_one]
          rw [Finset.sum_congr rfl hrew]
          have hbij : ∑ s ∈ Finset.univ.erase (1 : ZMod p), χ₂ (u + (u - 1) * (s - 1)⁻¹) =
              ∑ w ∈ Finset.univ.erase u, χ₂ w := by
            have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
            refine Finset.sum_bij (fun s _ => u + (u - 1) * (s - 1)⁻¹) ?_ ?_ ?_ ?_
            · intro s hs
              have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro heq
              have : (u - 1) * (s - 1)⁻¹ = 0 := by linear_combination heq
              exact (mul_eq_zero.mp this).elim hu1' (inv_ne_zero hs1)
            · intro s₁ h1 s₂ h2 heq
              have hs1 : s₁ - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp h1).1
              have hs2 : s₂ - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp h2).1
              have hinv : (s₁ - 1)⁻¹ = (s₂ - 1)⁻¹ :=
                mul_left_cancel₀ hu1' (by linear_combination heq)
              have : s₁ - 1 = s₂ - 1 := inv_injective hinv
              linear_combination this
            · intro w hw
              have hwu : w - u ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hw).1
              refine ⟨1 + (u - 1) * (w - u)⁻¹, ?_, ?_⟩
              · rw [Finset.mem_erase]
                refine ⟨?_, Finset.mem_univ _⟩
                intro heq
                have : (u - 1) * (w - u)⁻¹ = 0 := by linear_combination heq
                exact (mul_eq_zero.mp this).elim hu1' (inv_ne_zero hwu)
              · field_simp [hu1', hwu]; ring
            · intro _ _; rfl
          rw [hbij]
          have := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) χ₂ (Finset.mem_univ u)
          rw [hsum_χ₂] at this
          omega
        have h0 : ∑ s ∈ Finset.univ.erase (0 : ZMod p), χ₂ (u * s - 1) * χ₂ (s - 1) = -χ₂ u - 1 := by
          have := Finset.sum_erase_add (Finset.univ : Finset (ZMod p))
            (fun s => χ₂ (u * s - 1) * χ₂ (s - 1)) (Finset.mem_univ (0 : ZMod p))
          rw [hfull, mul_zero, zero_sub, hχ₂_neg1, mul_one] at this
          omega
        have hcast := congrArg (Int.cast (R := GaussianInt)) h0
        simpa [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_neg] using hcast
      have h1_term : ∑ s ∈ Finset.univ.erase (0 : ZMod p),
          χ₄ 1 * (χ₂ (1 * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) = (p : GaussianInt) - 2 := by
        rw [hχ₄_1]
        have h1mem : (1 : ZMod p) ∈ Finset.univ.erase 0 := by simp
        rw [← Finset.sum_erase_add _ _ h1mem, one_mul, sub_self, hχ₂_0, Int.cast_zero,
          mul_zero, add_zero]
        have hones : ∀ s ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
            (1 : GaussianInt) * (χ₂ (1 * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) = 1 := by
          intro s hs
          have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1
          rw [one_mul, one_mul, ← Int.cast_mul, hχ₂_sq (s - 1) hs1, Int.cast_one]
        have hcard1 : ((Finset.univ.erase (0 : ZMod p)).erase 1).card = p - 2 := by
          rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card]; omega
        rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one, hcard1]
        have hp2' : 2 ≤ p := hp.two_le
        push_cast [Nat.cast_sub hp2']; rfl
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
      have h0_outer : ∑ s ∈ Finset.univ.erase (0 : ZMod p),
          χ₄ 0 * (χ₂ (0 * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) = 0 := by simp [hχ0]
      rw [h0_outer, add_zero]
      have h1mem : (1 : ZMod p) ∈ Finset.univ.erase 0 := by simp
      rw [← Finset.sum_erase_add _ _ h1mem, h1_term]
      have hrest : ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
          ∑ s ∈ Finset.univ.erase (0 : ZMod p),
            χ₄ u * (χ₂ (u * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) = 2 := by
        have hrew : ∀ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
            ∑ s ∈ Finset.univ.erase (0 : ZMod p),
              χ₄ u * (χ₂ (u * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) =
            -(star (χ₄ u)) - χ₄ u := by
          intro u hu
          have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
          have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          have hpull : ∑ s ∈ Finset.univ.erase (0 : ZMod p),
              χ₄ u * (χ₂ (u * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) =
              χ₄ u * ∑ s ∈ Finset.univ.erase (0 : ZMod p),
                (χ₂ (u * s - 1) : GaussianInt) * (χ₂ (s - 1) : GaussianInt) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [hpull, hinner u hu0 hu1]
          have hχ3 : χ₄ u * (χ₂ u : GaussianInt) = star (χ₄ u) := by
            rw [← hχsq u]
            rcases hχvals u hu0 with h | h | h | h <;> rw [h] <;> decide
          linear_combination -hχ3
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have hsum_S : ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, χ₄ u = -1 := by
          have h0 : ∑ u ∈ Finset.univ.erase (0 : ZMod p), χ₄ u = 0 := by
            rw [← hsum_χ₄, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), hχ0, add_zero]
          have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) χ₄ h1mem
          rw [h0, hχ₄_1] at h1; linear_combination h1
        have hsum_star_S : ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, star (χ₄ u) = -1 := by
          rw [← star_sum, hsum_S]; decide
        rw [hsum_star_S, hsum_S]; ring
      rw [hrest]; ring
    have hπnorm : (π.norm : GaussianInt) = (p : GaussianInt) := by
      rw [Zsqrtd.norm_eq_mul_conj]
      dsimp only [π]
      simpa [star_neg, neg_mul, mul_neg] using hJnorm
    exact congrArg Zsqrtd.re hπnorm
  · -- 3. `2 * π.re = p + 1 - Nat.card E_1.Point = -∑ x, χ₂(x^3 - x)`.
    rw [card_points_E1_mod_p hp hp2]
    -- Show `∑ x, χ₂(x^3 - x) = 2 * J₀.re`!
    have h2re : 2 * J₀.re = ∑ x : ZMod p, χ₂ (x ^ 3 - x) := by
      have hJ_plus : (J₀ + star J₀).re = 2 * J₀.re := by
        change J₀.re + J₀.re = 2 * J₀.re; ring
      rw [← hJ_plus]
      have hsum_pair : J₀ + star J₀ =
          ∑ t : ZMod p, (χ₄ t + star (χ₄ t)) * (χ₂ (t - 1) : GaussianInt) := by
        dsimp only [J₀]
        rw [star_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [star_mul, mul_comm (star (χ₂ (t - 1) : GaussianInt))]
        have hs : star (χ₂ (t - 1) : GaussianInt) = (χ₂ (t - 1) : GaussianInt) := by ext <;> simp
        rw [hs]; ring
      -- For each `t : ZMod p`, `(χ₄ t + star (χ₄ t)).re = ∑_{x : ZMod p, x^2 = t} χ₂ x`!
      have hfiber : ∀ t : ZMod p,
          ((χ₄ t + star (χ₄ t)) * (χ₂ (t - 1) : GaussianInt)).re =
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = t), χ₂ (x ^ 3 - x) := by
        intro t
        have hre_mul : ((χ₄ t + star (χ₄ t)) * (χ₂ (t - 1) : GaussianInt)).re =
            (χ₄ t + star (χ₄ t)).re * χ₂ (t - 1) := by
          change (χ₄ t + star (χ₄ t)).re * χ₂ (t - 1) + (-1) * (χ₄ t + star (χ₄ t)).im * 0 = _
          ring
        rw [hre_mul]
        by_cases ht0 : t = 0
        · subst ht0
          have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p)) = {0} := by
            ext x; simp
          rw [hfilt, Finset.sum_singleton, hχ0]; simp [χ₂]
        · by_cases hsq : IsSquare t
          · obtain ⟨r, hr⟩ := hsq
            have hr2 : r ^ 2 = t := by simpa [sq] using hr.symm
            have hr0 : r ≠ 0 := fun h0 => ht0 (by rw [← hr2, h0]; simp)
            have h2ne : (2 : ZMod p) ≠ 0 := by
              intro h0
              have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
            have hrneg : r ≠ -r := by
              intro h
              have : (2 : ZMod p) * r = 0 := by linear_combination h
              exact (mul_eq_zero.mp this).elim h2ne hr0
            have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ 2 = t) = {r, -r} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hx
                have : (x - r) * (x + r) = 0 := by linear_combination hx - hr2
                rcases mul_eq_zero.mp this with h1 | h2
                · left; exact sub_eq_zero.mp h1
                · right; exact eq_neg_of_add_eq_zero_left h2
              · rintro (rfl | rfl)
                · exact hr2
                · simpa using hr2
            rw [hfilt, Finset.sum_pair hrneg]
            have hχ₄_t : χ₄ t = (χ₂ r : GaussianInt) := by
              rw [← hr2, pow_two, hχmul, ← pow_two, hχsq r]
            have hre2 : (χ₄ t + star (χ₄ t)).re = 2 * χ₂ r := by
              rw [hχ₄_t]; change χ₂ r + χ₂ r = 2 * χ₂ r; ring
            rw [hre2]
            have h1 : r ^ 3 - r = r * (t - 1) := by rw [← hr2]; ring
            have h2 : (-r) ^ 3 - (-r) = (-1 : ZMod p) * (r * (t - 1)) := by rw [← hr2]; ring
            rw [h1, h2, hχ₂_mul, hχ₂_mul, hχ₂_neg1, one_mul, hχ₂_mul]
            ring
          · have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ 2 = t) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact hsq ⟨x, by simpa [sq] using hx.symm⟩
            rw [hfilt, Finset.sum_empty]
            have hleg : legendreSym p (t.val : ℤ) = -1 := by
              have hcast : ((t.val : ℤ) : ZMod p) = t := by simp
              rw [legendreSym.eq_neg_one_iff p, hcast]; exact hsq
            have hsqt : χ₄ t ^ 2 = -1 := by rw [hχsq t, hleg]; simp
            have him_only : χ₄ t = ⟨0, 1⟩ ∨ χ₄ t = ⟨0, -1⟩ := by
              rcases hχvals t ht0 with h | h | h | h
              · rw [h] at hsqt; exact absurd hsqt (by decide)
              · rw [h] at hsqt; exact absurd hsqt (by decide)
              · left; exact h
              · right; exact h
            rcases him_only with h | h <;> rw [h] <;> simp
      rw [hsum_pair]
      have hre_sum : (∑ t : ZMod p, (χ₄ t + star (χ₄ t)) * (χ₂ (t - 1) : GaussianInt)).re =
          ∑ t : ZMod p, ((χ₄ t + star (χ₄ t)) * (χ₂ (t - 1) : GaussianInt)).re :=
        map_sum (AddMonoidHom.mk' Zsqrtd.re (fun _ _ => rfl)) _ _
      rw [hre_sum, Finset.sum_congr rfl fun t _ => hfiber t]
      exact Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 2)
        (fun _ _ => Finset.mem_univ _) (fun x => χ₂ (x ^ 3 - x))
    change 2 * (-J₀.re) = _
    linarith

/-- For prime `p ≡ 1 (mod 4)`, `cTheta (p ^ k)` satisfies the Euler-factor recurrence! -/
theorem cTheta_prime_pow_mod4_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    cTheta (p ^ k) = E1.LFunction (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  let E_1 : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨π, hπ_prim, hπ_norm, hπ_ap⟩ := gauss_jacobi_sum_E1 hp hp4
  let a_p : ℤ := (p : ℤ) + 1 - (Nat.card E_1.toAffine.Point : ℤ)
  -- `π` and `star π` are non-associated primes in `ℤ[i]` with `π * star π = p`.
  have hπ_irr : Irreducible π := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := (Zsqrtd.norm_eq_one_iff' (by decide) π).mpr hu
      rw [hπ_norm] at this; exact hp.ne_one (by omega)
    · have hn : a.norm * b.norm = (p : ℤ) := by rw [← Zsqrtd.norm_mul, ← hab, hπ_norm]
      have ha0 : 0 ≤ a.norm := gaussianInt_norm_nonneg a
      have hb0 : 0 ≤ b.norm := gaussianInt_norm_nonneg b
      have hdvd : a.norm.natAbs ∣ p := ⟨b.norm.natAbs, by
        zify [Int.natAbs_of_nonneg ha0, Int.natAbs_of_nonneg hb0]; exact hn.symm⟩
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2
      · left; rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
        have : a.norm = (a.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg ha0).symm
        omega
      · right; rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
        have h1 : a.norm = (a.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg ha0).symm
        have ha_eq : a.norm = (p : ℤ) := by rw [h1, h2]
        have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [ha_eq] at hn
        exact mul_left_cancel₀ hp0 (by simpa using hn)
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hsπ_prim : IsPrimary (star π) := isPrimary_star hπ_prim
  have hπ_ne_sπ : π ≠ star π := by
    intro h
    have him : π.im = 0 := by
      have := congrArg Zsqrtd.im h
      change π.im = -π.im at this; omega
    have hsq : π.re ^ 2 = (p : ℤ) := by
      rw [← hπ_norm]; change _ = π.re * π.re - (-1) * π.im * π.im; rw [him]; ring
    have hdvd : π.re.natAbs ∣ p := ⟨π.re.natAbs, by
      zify; rw [← pow_two, sq_abs]; exact hsq.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · have : π.re ^ 2 = 1 := by
        have hsq1 : (π.re.natAbs : ℤ) ^ 2 = 1 := by rw [h1]; norm_num
        rwa [Int.natAbs_sq] at hsq1
      have : p = 1 := by omega
      exact hp.ne_one this
    · have : π.re ^ 2 = (p : ℤ) ^ 2 := by
        have hsq2 : (π.re.natAbs : ℤ) ^ 2 = (p : ℤ) ^ 2 := by rw [h2]
        rwa [Int.natAbs_sq] at hsq2
      have : (p : ℤ) ≥ 2 := by exact_mod_cast hp.two_le
      nlinarith
  have hcop_π : IsCoprime π (star π) := by
    have hnotdvd : ¬ π ∣ star π := by
      intro hd
      obtain ⟨q, hq⟩ := hd
      have hqn : q.norm = 1 := by
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, hπ_norm] at this
        have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        exact mul_left_cancel₀ hp0 (by simpa using this.symm)
      have hqu : IsUnit q := (Zsqrtd.norm_eq_one_iff' (by decide) q).mp hqn
      exact hπ_ne_sπ (primary_eq_of_associated hπ_prim hsπ_prim ⟨hqu.unit, hq.symm⟩)
    exact hπ_prime.coprime_iff_not_dvd.mpr hnotdvd
  -- Primary elements of norm `p ^ m` are exactly `π ^ j * (star π) ^ (m - j)` for `j ≤ m`.
  have hset : ∀ m : ℕ, primaryNormSet (p ^ m) =
      (Finset.range (m + 1)).image (fun j => π ^ j * (star π) ^ (m - j)) := by
    intro m
    ext α
    rw [mem_primaryNormSet, Finset.mem_image]
    constructor
    · rintro ⟨hα, hn⟩
      -- Induct on `m`!
      have hchar : ∀ (r : ℕ) (β : GaussianInt), IsPrimary β → β.norm = (p : ℤ) ^ r →
          ∃ j < r + 1, π ^ j * (star π) ^ (r - j) = β := by
        intro r
        induction r with
        | zero =>
          intro β hβ hβn
          have hu : IsUnit β := (Zsqrtd.norm_eq_one_iff' (by decide) β).mp (by simpa using hβn)
          refine ⟨0, by omega, ?_⟩
          simpa using (primary_eq_of_associated hβ isPrimary_one ⟨hu.unit⁻¹, by simp⟩).symm
        | succ r ih =>
          intro β hβ hβn
          have hπ_dvd_prod : π ∣ β * star β := by
            rw [← Zsqrtd.norm_eq_mul_conj, hβn]
            have hpmul : (p : GaussianInt) = π * star π := by
              rw [← Zsqrtd.norm_eq_mul_conj, hπ_norm]; simp
            refine ⟨star π * (p : GaussianInt) ^ r, ?_⟩
            have hcast_pow : (((p : ℤ) ^ (r + 1) : ℤ) : GaussianInt) = (p : GaussianInt) * (p : GaussianInt) ^ r := by
              push_cast; rw [pow_succ']
            rw [hcast_pow, hpmul]; ring
          have hdiv : π ∣ β ∨ star π ∣ β := by
            rcases hπ_prime.dvd_or_dvd hπ_dvd_prod with h1 | h1
            · left; exact h1
            · right
              obtain ⟨q, hq⟩ := h1
              refine ⟨star q, ?_⟩
              have := congrArg star hq
              simpa [star_mul, star_star, mul_comm] using this
          rcases hdiv with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hqn : q.norm = (p : ℤ) ^ r := by
              have := congrArg Zsqrtd.norm hq
              rw [Zsqrtd.norm_mul, hπ_norm, hβn, pow_succ'] at this
              have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
              exact mul_left_cancel₀ hp0 this.symm
            have hq_odd : q.norm % 2 = 1 := by
              rw [hqn]; exact int_pow_emod_two (by omega) r
            obtain ⟨ε, ⟨hεu, hεp⟩, _⟩ := existsUnique_primary_unit hq_odd
            have hεβ : IsPrimary (ε * β) := by
              rw [hq, show ε * (π * q) = π * (ε * q) by ring]
              exact isPrimary_mul hπ_prim hεp
            have hε1 : ε = 1 := by
              have h1 := primary_eq_of_associated hβ hεβ ⟨hεu.unit, mul_comm β ε⟩
              have hβ0 : β ≠ 0 := by
                intro h0; rw [h0] at hβn; simp at hβn
                exact (pow_ne_zero (r + 1) (Nat.cast_ne_zero.mpr hp.ne_zero)) hβn.symm
              have : (ε - 1) * β = 0 := by linear_combination -h1
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hβ0)
            have hq_prim : IsPrimary q := by simpa [hε1] using hεp
            obtain ⟨j, hj, hjeq⟩ := ih q hq_prim hqn
            refine ⟨j + 1, by omega, ?_⟩
            rw [hq, ← hjeq, show r + 1 - (j + 1) = r - j by omega, pow_succ']
            ring
          · have hqn : q.norm = (p : ℤ) ^ r := by
              have := congrArg Zsqrtd.norm hq
              rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπ_norm, hβn, pow_succ'] at this
              have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
              exact mul_left_cancel₀ hp0 this.symm
            have hq_odd : q.norm % 2 = 1 := by
              rw [hqn]; exact int_pow_emod_two (by omega) r
            obtain ⟨ε, ⟨hεu, hεp⟩, _⟩ := existsUnique_primary_unit hq_odd
            have hεβ : IsPrimary (ε * β) := by
              rw [hq, show ε * (star π * q) = star π * (ε * q) by ring]
              exact isPrimary_mul hsπ_prim hεp
            have hε1 : ε = 1 := by
              have h1 := primary_eq_of_associated hβ hεβ ⟨hεu.unit, mul_comm β ε⟩
              have hβ0 : β ≠ 0 := by
                intro h0; rw [h0] at hβn; simp at hβn
                exact (pow_ne_zero (r + 1) (Nat.cast_ne_zero.mpr hp.ne_zero)) hβn.symm
              have : (ε - 1) * β = 0 := by linear_combination -h1
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hβ0)
            have hq_prim : IsPrimary q := by simpa [hε1] using hεp
            obtain ⟨j, hj, hjeq⟩ := ih q hq_prim hqn
            refine ⟨j, by omega, ?_⟩
            rw [hq, ← hjeq, show r + 1 - j = (r - j) + 1 by omega, pow_succ']
            ring
      obtain ⟨j, hj, hjeq⟩ := hchar m α hα (by simpa using hn)
      exact ⟨j, Finset.mem_range.mpr hj, hjeq⟩
    · rintro ⟨j, hj, rfl⟩
      have hpow_prim : ∀ (γ : GaussianInt) (r : ℕ), IsPrimary γ → IsPrimary (γ ^ r) := by
        intro γ r hγ
        induction r with
        | zero => simpa using isPrimary_one
        | succ r ih => rw [pow_succ]; exact isPrimary_mul ih hγ
      refine ⟨isPrimary_mul (hpow_prim π j hπ_prim) (hpow_prim (star π) (m - j) hsπ_prim), ?_⟩
      rw [Zsqrtd.norm_mul, gaussianInt_norm_pow, gaussianInt_norm_pow, Zsqrtd.norm_conj, hπ_norm,
        ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      push_cast; rfl
  -- Distinctness of `π ^ j * (star π) ^ (m - j)` for `j ∈ range (m + 1)`.
  have hinj : ∀ m : ℕ, Set.InjOn (fun j : ℕ => π ^ j * (star π) ^ (m - j)) (Finset.range (m + 1)) := by
    intro m j₁ hj₁ j₂ hj₂ heq
    have hlt1 : j₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have hlt2 : j₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ heq.symm hlt2 hlt1 (by omega)).symm
    by_contra hne
    have hlt : j₁ < j₂ := lt_of_le_of_ne hle hne
    have hπ0 : π ≠ 0 := hπ_prime.ne_zero
    have hsπ0 : star π ≠ 0 := by intro h0; exact hπ0 (by simpa using congrArg star h0)
    have h1 : π ^ j₁ * (star π) ^ (m - j₂) * (star π) ^ (j₂ - j₁) =
        π ^ j₁ * (star π) ^ (m - j₂) * π ^ (j₂ - j₁) := by
      have ha : m - j₁ = (m - j₂) + (j₂ - j₁) := by omega
      have hb : j₂ = j₁ + (j₂ - j₁) := by omega
      calc π ^ j₁ * (star π) ^ (m - j₂) * (star π) ^ (j₂ - j₁)
          = π ^ j₁ * (star π) ^ (m - j₁) := by rw [mul_assoc, ← pow_add, ← ha]
        _ = π ^ j₂ * (star π) ^ (m - j₂) := heq
        _ = π ^ j₁ * (star π) ^ (m - j₂) * π ^ (j₂ - j₁) := by
            have hpow : π ^ j₂ = π ^ j₁ * π ^ (j₂ - j₁) := by rw [← pow_add, ← hb]
            rw [hpow]; ring
    have h2 : (star π) ^ (j₂ - j₁) = π ^ (j₂ - j₁) :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j₁ hπ0) (pow_ne_zero (m - j₂) hsπ0)) h1
    have hdvd : π ∣ (star π) ^ (j₂ - j₁) := h2 ▸ dvd_pow_self π (by omega)
    have hdvd1 : π ∣ star π := hπ_prime.dvd_of_dvd_pow hdvd
    exact hπ_prime.not_isUnit (hcop_π.isUnit_of_dvd' dvd_rfl hdvd1)
  have hc_sum : ∀ m : ℕ, cTheta (p ^ m) = ∑ j ∈ Finset.range (m + 1), (π ^ j * (star π) ^ (m - j)).re := by
    intro m
    rw [cTheta, hset m, Finset.sum_image (fun a ha b hb h => hinj m ha hb h)]
  -- Verify recurrence `cTheta (p ^ (m + 2)) = a_p * cTheta (p ^ (m + 1)) - p * cTheta (p ^ m)`.
  have hrec : ∀ m : ℕ, cTheta (p ^ (m + 2)) = a_p * cTheta (p ^ (m + 1)) - (p : ℤ) * cTheta (p ^ m) := by
    intro m
    let S : ℕ → GaussianInt := fun r => ∑ j ∈ Finset.range (r + 1), π ^ j * (star π) ^ (r - j)
    have hS_re : ∀ r : ℕ, (S r).re = cTheta (p ^ r) := fun r => by
      rw [hc_sum r]
      exact map_sum (AddMonoidHom.mk' Zsqrtd.re (fun _ _ => rfl)) _ _
    have hS_id : S (m + 2) = (π + star π) * S (m + 1) - (π * star π) * S m := by
      dsimp only [S]
      have h1 : (π + star π) * ∑ j ∈ Finset.range (m + 2), π ^ j * (star π) ^ (m + 1 - j) =
          (∑ j ∈ Finset.range (m + 2), π ^ (j + 1) * (star π) ^ (m + 1 - j)) +
          (∑ j ∈ Finset.range (m + 2), π ^ j * (star π) ^ (m + 2 - j)) := by
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show m + 2 - j = (m + 1 - j) + 1 by omega, pow_succ']; ring
      have h2 : ∑ j ∈ Finset.range (m + 2), π ^ (j + 1) * (star π) ^ (m + 1 - j) =
          π ^ (m + 2) + (π * star π) * ∑ j ∈ Finset.range (m + 1), π ^ j * (star π) ^ (m - j) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ', pow_succ']; ring
      rw [h1, h2, Finset.sum_range_succ (n := m + 2), Nat.sub_self, pow_zero, mul_one]
      ring
    have hπ_sum : π + star π = (a_p : GaussianInt) := by
      ext
      · change π.re + π.re = a_p; linarith [hπ_ap]
      · change π.im + (-π.im) = 0; ring
    have hπ_prod : π * star π = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hπ_norm]; simp
    rw [hπ_sum, hπ_prod] at hS_id
    have hre := congrArg Zsqrtd.re hS_id
    have hmul_re : ∀ (z : ℤ) (w : GaussianInt), ((z : GaussianInt) * w).re = z * w.re := by
      intro z w; change z * w.re + (-1) * 0 * w.im = _; ring
    have hmul_nat : ((p : GaussianInt) * S m).re = (p : ℤ) * (S m).re := by
      change (p : ℤ) * (S m).re + (-1) * 0 * (S m).im = _; ring
    have hsub_re : (((a_p : GaussianInt) * S (m + 1)) - ((p : GaussianInt) * S m)).re =
        ((a_p : GaussianInt) * S (m + 1)).re - ((p : GaussianInt) * S m).re := rfl
    rw [hsub_re, hmul_re, hmul_nat, hS_re (m + 2), hS_re (m + 1), hS_re m] at hre
    exact hre
  have hc0 : cTheta (p ^ 0) = 1 := by simpa using cTheta_one
  have hc1 : cTheta (p ^ 1) = a_p := by
    rw [hc_sum 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, mul_one]
    change π.re + π.re = a_p
    linarith [hπ_ap]
  rw [LFunction_prime_pow E1 hp k]
  simp only [WeierstrassCurve.localPowerSeries]
  rw [localPolynomial_E1_good hp hp2]
  exact (invOfUnit_quad_eq_of_rec a_p (p : ℤ) (fun r => cTheta (p ^ r)) hc0 hc1 hrec k).symm

/-- **Milestone 1 Main Theorem**: `E₁.LFunction N = cTheta N` for all `N ≥ 1`. -/
theorem LFunction_E1_eq_cTheta (N : ℕ) (hN : 1 ≤ N) : E1.LFunction N = cTheta N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN1 : N = 1
    · subst hN1
      rw [(isMultiplicative_LFunction E1).map_one, cTheta_one]
    · have hN0 : N ≠ 0 := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      let k := N.factorization p
      have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp hN0 hp_dvd
      let q := N / p ^ k
      have hsplit : p ^ k * q = N := Nat.ordProj_mul_ordCompl_eq_self N p
      have hcop : Nat.Coprime (p ^ k) q := (Nat.coprime_ordCompl hp hN0).pow_left _
      have hq_lt : q < N := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hpk_gt
      have hq_pos : 1 ≤ q := by
        by_contra h0; push Not at h0
        have hq0 : q = 0 := Nat.lt_one_iff.mp h0
        rw [hq0, mul_zero] at hsplit; exact hN0 hsplit.symm
      rw [← hsplit, (isMultiplicative_LFunction E1).map_mul_of_coprime hcop,
        cTheta_mul_of_coprime hcop, ih q hq_lt hq_pos]
      congr 1
      rcases hp.eq_two_or_odd with hp2 | hodd
      · rw [hp2, LFunction_E1_prime_pow_two hk_pos, cTheta_even (dvd_pow_self 2 (by omega))]
      · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hmod4 with hp1 | hp3
        · exact (cTheta_prime_pow_mod4_one hp hp1 k).symm
        · rw [cTheta_prime_pow_mod4_three hp hp3 k, LFunction_prime_pow E1 hp k]
          simp only [WeierstrassCurve.localPowerSeries]
          rw [localPolynomial_E1_good hp (by omega), ap_E1_eq_zero_of_mod_four_eq_three hp hp3]
          refine invOfUnit_quad_eq_of_rec 0 (p : ℤ)
            (fun r => if Even r then (-(p : ℤ)) ^ (r / 2) else 0) (by simp) (by simp) ?_ k
          intro r
          by_cases hr : Even r
          · have hr1 : ¬ Even (r + 1) := by rwa [Nat.even_add_one, not_not]
            have hr2 : Even (r + 2) := by simpa [Nat.even_add] using hr
            simp only [hr, hr1, hr2, ↓reduceIte, mul_zero, zero_sub,
              show (r + 2) / 2 = r / 2 + 1 by omega, pow_succ']
            ring
          · have hr1 : Even (r + 1) := by rwa [Nat.even_add_one]
            have hr2 : ¬ Even (r + 2) := by simpa [Nat.even_add] using hr
            simp [hr, hr1, hr2]

/-! ### Part 2: Modular theta series, Atkin-Lehner involution, and positivity on `i ℝ_{>0}` -/

section AnalyticTheta

open Complex Filter Topology MeasureTheory

/-- `thetaA τ = -(1 / (2 π)) * jacobiTheta₂' (1/4) (2 τ) = ∑' m : ℤ, (-1)^m (2m+1) exp(2πi (2m+1)^2 τ)`. -/
noncomputable def thetaA (τ : ℂ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ))) * jacobiTheta₂' (1 / 4) (2 * τ)

/-- `thetaB τ = jacobiTheta₂ (1/2) (8 τ) = ∑' k : ℤ, (-1)^k exp(8πi k^2 τ)`. -/
noncomputable def thetaB (τ : ℂ) : ℂ :=
  jacobiTheta₂ (1 / 2) (8 * τ)

/-- Weight-2 cusp form for `E₁ : y^2 = x^3 - x`: `thetaE1 τ = (1/2) * thetaA τ * thetaB τ`. -/
noncomputable def thetaE1 (τ : ℂ) : ℂ :=
  (1 / 2 : ℂ) * thetaA τ * thetaB τ

private lemma cexp_pi_mul_I_div_two_mul_int (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 4 : ℂ)) = Complex.I ^ n := by
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 4 : ℂ) =
      (n : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

private lemma cexp_pi_mul_I_mul_int (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n := by
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2 : ℂ) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Explicit `ℤ`-series for `thetaB τ`. -/
theorem thetaB_eq_tsum (τ : ℂ) :
    thetaB τ = ∑' k : ℤ, (-1 : ℂ) ^ k * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ) := by
  unfold thetaB jacobiTheta₂ jacobiTheta₂_term
  refine tsum_congr fun k => ?_
  rw [Complex.exp_add, cexp_pi_mul_I_mul_int k]
  congr 2; ring

/-- Summability of the `thetaB` terms for `0 < τ.im`. -/
theorem summable_thetaB_terms {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun k : ℤ => (-1 : ℂ) ^ k * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ)) := by
  have h := (summable_jacobiTheta₂_term_iff (1 / 2) (8 * τ)).mpr (by
    rw [show (8 * τ).im = 8 * τ.im by simp]; linarith)
  refine h.congr fun k => ?_
  dsimp only [jacobiTheta₂_term]
  rw [Complex.exp_add, cexp_pi_mul_I_mul_int k]
  congr 2; ring

private lemma norm_cexp_real_mul_I_mul (c : ℝ) (τ : ℂ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * τ)‖ = Real.exp (-c * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma neg_one_zpow_neg_C (m : ℤ) : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
  rw [← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_neg_R (m : ℤ) : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := by
  rw [← inv_zpow, inv_neg, inv_one]

private lemma tsum_sum_elim {α β γ : Type*} [AddCommMonoid γ] [TopologicalSpace γ] [T2Space γ]
    [ContinuousAdd γ] {f : α → γ} {g : β → γ} (hf : Summable f) (hg : Summable g) :
    ∑' s : α ⊕ β, Sum.elim f g s = (∑' a, f a) + (∑' b, g b) := by
  have h1 : HasSum (Sum.elim f (fun _ : β => (0 : γ))) (∑' a, f a) :=
    (Sum.inl_injective.hasSum_iff (f := Sum.elim f (fun _ : β => (0 : γ))) (fun s hs => by
      rcases s with a | b
      · exact absurd ⟨a, rfl⟩ hs
      · rfl)).mp hf.hasSum
  have h2 : HasSum (Sum.elim (fun _ : α => (0 : γ)) g) (∑' b, g b) :=
    (Sum.inr_injective.hasSum_iff (f := Sum.elim (fun _ : α => (0 : γ)) g) (fun s hs => by
      rcases s with a | b
      · rfl
      · exact absurd ⟨b, rfl⟩ hs)).mp hg.hasSum
  have hadd := h1.add h2
  convert hadd.tsum_eq using 1
  refine tsum_congr fun s => by rcases s with a | b <;> simp

private def intEquivUnitSumNatSumNat : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun := Sum.elim (fun _ => (0 : ℤ))
    (Sum.elim (fun n => ((n + 1 : ℕ) : ℤ)) (fun n => -((n + 1 : ℕ) : ℤ)))
  invFun := fun k =>
    if k = 0 then Sum.inl ()
    else if 0 < k then Sum.inr (Sum.inl (k.toNat - 1))
    else Sum.inr (Sum.inr ((-k).toNat - 1))
  left_inv := fun s => by
    rcases s with ⟨⟩ | (n | n)
    · simp
    · dsimp only [Sum.elim]
      have h1 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h2 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
      rw [if_neg h1, if_pos h2]
      congr 2
    · dsimp only [Sum.elim]
      have h1 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h2 : ¬ ((0 : ℤ) < -((n + 1 : ℕ) : ℤ)) := by omega
      rw [if_neg h1, if_neg h2]
      congr 2
  right_inv := fun k => by
    dsimp only
    split_ifs <;> (dsimp only [Sum.elim]; omega)

private lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  let e := intEquivUnitSumNatSumNat
  have hnat : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (fun a b h => by omega)
  have hneg_nat : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun a b h => by omega)
  have hsub : Summable (Sum.elim (fun n : ℕ => f ((n + 1 : ℕ) : ℤ))
      (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)))) :=
    ((e.summable_iff.mpr hf).comp_injective Sum.inr_injective).congr fun s => by
      rcases s with n | n <;> rfl
  have hcomp1 : f ∘ e = Sum.elim (fun _ : Unit => f 0)
      (Sum.elim (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)))) := by
    funext s; rcases s with ⟨⟩ | (n | n) <;> rfl
  calc ∑' k : ℤ, f k = ∑' s : Unit ⊕ (ℕ ⊕ ℕ), (f ∘ e) s := (e.tsum_eq f).symm
    _ = (∑' _ : Unit, f 0) + ∑' s : ℕ ⊕ ℕ,
          Sum.elim (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) s := by
        rw [hcomp1]; exact tsum_sum_elim (summable_of_hasFiniteSupport (Set.toFinite _)) hsub
    _ = f 0 + ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
        rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, tsum_sum_elim hnat hneg_nat]
    _ = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by ring

private def modEquivInt (M : ℕ) (hM : 0 < M) : Fin M × ℤ ≃ ℤ where
  toFun := fun p => (M : ℤ) * p.2 + (p.1.1 : ℤ)
  invFun := fun m => (⟨(m % (M : ℤ)).toNat, by
    have hMZ : (0 : ℤ) < (M : ℤ) := by omega
    have h1 := Int.emod_nonneg m hMZ.ne'
    have h2 := Int.emod_lt_of_pos m hMZ
    omega⟩, m / (M : ℤ))
  left_inv := fun ⟨⟨j, hj⟩, q⟩ => by
    ext
    · dsimp only
      rw [mul_comm (M : ℤ) q, Int.mul_add_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · dsimp only
      rw [mul_comm (M : ℤ) q, Int.mul_add_ediv_right _ _ (by omega : (M : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  right_inv := fun m => by
    dsimp only
    have hMZ : (0 : ℤ) < (M : ℤ) := by omega
    have h1 := Int.emod_nonneg m hMZ.ne'
    rw [Int.toNat_of_nonneg h1]
    exact Int.mul_ediv_add_emod m (M : ℤ)

/-- Summability of `‖thetaB_term‖` for `0 < τ.im`. -/
theorem summable_norm_thetaB_terms {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun k : ℤ => ‖(-1 : ℂ) ^ k * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ)‖) := by
  have h : Summable (fun k : ℤ => Real.exp (-8 * Real.pi * τ.im * (k : ℝ) ^ 2)) := by
    have := summable_pow_mul_jacobiTheta₂_term_bound 0 (show 0 < 8 * τ.im by linarith) 0
    refine this.congr fun k => ?_
    simp only [pow_zero, one_mul]
    congr 1; ring
  refine h.congr fun k => ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have harg : 8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ =
      (((8 * Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * τ) := by push_cast; ring
  rw [harg, norm_cexp_real_mul_I_mul]
  congr 1; ring

/-- Explicit `ℤ`-series for `thetaA τ`: `∑' m : ℤ, (-1)^m * (2m+1) * exp(2πi (2m+1)^2 τ)`. -/
theorem thetaA_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    thetaA τ = ∑' m : ℤ,
      (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ) := by
  have h2τ : 0 < (2 * τ).im := by rw [show (2 * τ).im = 2 * τ.im by simp]; linarith
  have hsum_all : Summable (fun n : ℤ => -(1 / (2 * (Real.pi : ℂ))) * jacobiTheta₂'_term n (1 / 4) (2 * τ)) :=
    ((summable_jacobiTheta₂'_term_iff (1 / 4) (2 * τ)).mpr h2τ).mul_left _
  have hterm : ∀ n : ℤ,
      -(1 / (2 * (Real.pi : ℂ))) * jacobiTheta₂'_term n (1 / 4) (2 * τ) =
      (-Complex.I) * (n : ℂ) * Complex.I ^ n *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ) := by
    intro n
    dsimp only [jacobiTheta₂'_term, jacobiTheta₂_term]
    rw [Complex.exp_add, cexp_pi_mul_I_div_two_mul_int n]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (2 * τ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ) := by congr 1; ring
    rw [hexp]
    field_simp [hpi, h2]
  -- Split `ℤ` into even `2m` and odd `2m + 1`.
  let f : ℤ → ℂ := fun n =>
    (-Complex.I) * (n : ℂ) * Complex.I ^ n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ)
  have hf_sum : Summable f := hsum_all.congr hterm
  have hA : thetaA τ = ∑' n : ℤ, f n := by
    unfold thetaA jacobiTheta₂'
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  rw [hA]
  -- Even part vanishes by `m ↦ -m`!
  have heven_sum : Summable (fun m : ℤ => f (2 * m)) :=
    hf_sum.comp_injective (fun a b h => by omega)
  have hodd_sum : Summable (fun m : ℤ => f (2 * m + 1)) :=
    hf_sum.comp_injective (fun a b h => by omega)
  have heven_zero : ∑' m : ℤ, f (2 * m) = 0 := by
    have hneg : ∀ m : ℤ, f (2 * (-m)) = - f (2 * m) := by
      intro m
      dsimp only [f]
      have hI2 : Complex.I ^ (2 * (-m)) = Complex.I ^ (2 * m) := by
        rw [zpow_mul, zpow_mul, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp,
          zpow_neg, neg_one_zpow_neg_C]
      rw [hI2]
      push_cast
      have hsq : (2 * -(m : ℂ)) ^ 2 = (2 * (m : ℂ)) ^ 2 := by ring
      rw [hsq]; ring
    have h1 : ∑' m : ℤ, f (2 * m) = ∑' m : ℤ, f (2 * (-m)) :=
      (Equiv.neg ℤ).tsum_eq (fun m => f (2 * m)) |>.symm
    have h2 : ∑' m : ℤ, f (2 * (-m)) = - ∑' m : ℤ, f (2 * m) := by
      simp_rw [hneg, tsum_neg]
    have h3 : (2 : ℂ) * ∑' m : ℤ, f (2 * m) = 0 := by linear_combination h1.trans h2
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  -- Combine via `Equiv` between `ℤ ⊕ ℤ` and `ℤ` (`Sum.inl m ↦ 2m`, `Sum.inr m ↦ 2m + 1`).
  let e : ℤ ⊕ ℤ ≃ ℤ :=
    { toFun := Sum.elim (fun m => 2 * m) (fun m => 2 * m + 1)
      invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun s => by
        rcases s with m | m
        · simp
        · simp; omega
      right_inv := fun n => by
        dsimp only
        split_ifs
        · dsimp only [Sum.elim]; omega
        · dsimp only [Sum.elim]; omega }
  have hsplit : ∑' n : ℤ, f n = (∑' m : ℤ, f (2 * m)) + (∑' m : ℤ, f (2 * m + 1)) := by
    rw [← e.tsum_eq f]
    have hcomp : f ∘ e = Sum.elim (fun m => f (2 * m)) (fun m => f (2 * m + 1)) := by
      funext s; rcases s with m | m <;> rfl
    rw [show (fun x => f (e x)) = f ∘ e from rfl, hcomp]
    exact tsum_sum_elim heven_sum hodd_sum
  rw [hsplit, heven_zero, zero_add]
  refine tsum_congr fun m => ?_
  dsimp only [f]
  have hIodd : (-Complex.I) * ((2 * m + 1 : ℤ) : ℂ) * Complex.I ^ (2 * m + 1) =
      (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) := by
    rw [zpow_add₀ Complex.I_ne_zero, zpow_one, zpow_mul,
      show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp]
    calc (-Complex.I) * ((2 * m + 1 : ℤ) : ℂ) * ((-1 : ℂ) ^ m * Complex.I)
        = (- (Complex.I * Complex.I)) * (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) := by ring
      _ = (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [hIodd]

/-- Summability of `‖thetaA_term‖` for `0 < τ.im`. -/
theorem summable_norm_thetaA_terms {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun m : ℤ =>
      ‖(-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ)‖) := by
  have h1 : Summable (fun n : ℤ => ‖(n : ℂ)‖ * Real.exp (-2 * Real.pi * τ.im * (n : ℝ) ^ 2)) := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (show 0 < 2 * τ.im by linarith) 1
    refine h.congr fun n => ?_
    simp only [pow_one, Complex.norm_intCast, mul_zero]
    congr 1
    · exact Int.cast_abs
    · congr 1; ring
  have hcomp : Summable (fun m : ℤ =>
      ‖((2 * m + 1 : ℤ) : ℂ)‖ * Real.exp (-2 * Real.pi * τ.im * ((2 * m + 1 : ℤ) : ℝ) ^ 2)) :=
    h1.comp_injective (fun a b h => by omega)
  refine hcomp.congr fun m => ?_
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ =
      (((2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * τ) := by push_cast; ring
  rw [harg, norm_cexp_real_mul_I_mul]
  congr 2; ring

/-- Finite-fiber identity for `thetaA * thetaB`: summing `(-1)^(m+k) (2m+1)` over `(2m+1)^2 + 4k^2 = N`
equals `2 * cTheta N`. -/
theorem sum_odd_even_fiber_eq_two_cTheta (N : ℕ) :
    ∑ p ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
        (fun p : ℤ × ℤ => (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (N : ℤ)),
      ((-1 : ℤ) ^ (p.1 + p.2).natAbs * (2 * p.1 + 1) : ℤ) = 2 * cTheta N := by
  -- Biject `S_N` with `primaryNormSet N ×ˢ ({false, true} : Finset Bool)`:
  -- `(α, false) ↦ ((α.re - 1)/2, α.im / 2)`, `(α, true) ↦ ((-α.re - 1)/2, -α.im / 2)`.
  let S := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
    (fun p : ℤ × ℤ => (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (N : ℤ))
  have hsign : ∀ z : ℤ, ((-1 : ℤ) ^ z.natAbs : ℤ) = if z % 2 = 0 then 1 else -1 := by
    intro z
    by_cases hz : z % 2 = 0
    · simp only [hz, ↓reduceIte]
      have hev : Even z.natAbs := by
        rw [Nat.even_iff]; omega
      exact hev.neg_one_pow
    · simp only [hz, ↓reduceIte]
      have hodd : Odd z.natAbs := by
        rw [Nat.odd_iff]; omega
      exact hodd.neg_one_pow
  have hbij : ∑ p ∈ S, ((-1 : ℤ) ^ (p.1 + p.2).natAbs * (2 * p.1 + 1) : ℤ) =
      ∑ q ∈ primaryNormSet N ×ˢ ({false, true} : Finset Bool), q.1.re := by
    refine Finset.sum_bij
      (fun p _ =>
        if (p.1 + p.2) % 2 = 0 then (⟨2 * p.1 + 1, 2 * p.2⟩, false)
        else (⟨-(2 * p.1 + 1), -(2 * p.2)⟩, true))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Finset.mem_product, mem_primaryNormSet]
      split_ifs with hpar
      · refine ⟨⟨?_, ?_⟩, by simp⟩
        · change (2 * p.1 + 1) % 2 = 1 ∧ (2 * p.2) % 2 = 0 ∧ ((2 * p.1 + 1) + 2 * p.2) % 4 = 1
          omega
        · change (2 * p.1 + 1) * (2 * p.1 + 1) - (-1) * (2 * p.2) * (2 * p.2) = (N : ℤ)
          linarith [hp.2]
      · refine ⟨⟨?_, ?_⟩, by simp⟩
        · change (-(2 * p.1 + 1)) % 2 = 1 ∧ (-(2 * p.2)) % 2 = 0 ∧ (-(2 * p.1 + 1) + -(2 * p.2)) % 4 = 1
          omega
        · change (-(2 * p.1 + 1)) * (-(2 * p.1 + 1)) - (-1) * (-(2 * p.2)) * (-(2 * p.2)) = (N : ℤ)
          linarith [hp.2]
    · intro p₁ _ p₂ _ h
      split_ifs at h with h1 h2
      · have hre := congrArg (fun x : GaussianInt × Bool => x.1.re) h
        have him := congrArg (fun x : GaussianInt × Bool => x.1.im) h
        dsimp at hre him; exact Prod.ext (by omega) (by omega)
      · exact absurd (congrArg Prod.snd h) (by simp)
      · exact absurd (congrArg Prod.snd h) (by simp)
      · have hre := congrArg (fun x : GaussianInt × Bool => x.1.re) h
        have him := congrArg (fun x : GaussianInt × Bool => x.1.im) h
        dsimp at hre him; exact Prod.ext (by omega) (by omega)
    · intro q hq
      rcases q with ⟨α, b⟩
      rw [Finset.mem_product, mem_primaryNormSet] at hq
      rcases hq with ⟨⟨⟨hα1, hα2, hα4⟩, hnorm⟩, _⟩
      dsimp only at hα1 hα2 hα4 hnorm
      have hsq : α.re ^ 2 + α.im ^ 2 = (N : ℤ) := by
        rw [← hnorm]; change _ = α.re * α.re - (-1) * α.im * α.im; ring
      cases b
      · refine ⟨((α.re - 1) / 2, α.im / 2), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have h1 : 2 * ((α.re - 1) / 2) + 1 = α.re := by omega
          have h2 : 2 * (α.im / 2) = α.im := by omega
          have hEq : (2 * ((α.re - 1) / 2) + 1) ^ 2 + 4 * (α.im / 2) ^ 2 = (N : ℤ) := by
            rw [h1, show 4 * (α.im / 2) ^ 2 = (2 * (α.im / 2)) ^ 2 by ring, h2]; exact hsq
          refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hEq⟩
        · have hpar : ((α.re - 1) / 2 + α.im / 2) % 2 = 0 := by omega
          simp only [hpar, ↓reduceIte]
          ext
          · dsimp; omega
          · dsimp; omega
          · rfl
      · refine ⟨((-α.re - 1) / 2, (-α.im) / 2), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have h1 : 2 * ((-α.re - 1) / 2) + 1 = -α.re := by omega
          have h2 : 2 * ((-α.im) / 2) = -α.im := by omega
          have hEq : (2 * ((-α.re - 1) / 2) + 1) ^ 2 + 4 * ((-α.im) / 2) ^ 2 = (N : ℤ) := by
            rw [h1, show 4 * ((-α.im) / 2) ^ 2 = (2 * ((-α.im) / 2)) ^ 2 by ring, h2]; linarith
          refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hEq⟩
        · have hpar : ¬ (((-α.re - 1) / 2 + (-α.im) / 2) % 2 = 0) := by omega
          simp only [hpar, ↓reduceIte]
          ext
          · dsimp; omega
          · dsimp; omega
          · rfl
    · intro p _
      rw [hsign]
      split_ifs <;> dsimp <;> ring
  rw [hbij, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_pair (by decide : false ≠ true), nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum, cTheta]

/-- **q-expansion of `thetaE1`**: `thetaE1 τ = ∑' j : ℕ, E1.LFunction (j + 1) * exp(2πi (j + 1) τ)`. -/
theorem thetaE1_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    thetaE1 τ = ∑' j : ℕ,
      (E1.LFunction (j + 1) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * τ) := by
  let fA : ℤ → ℂ := fun m =>
    (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ)
  let fB : ℤ → ℂ := fun k =>
    (-1 : ℂ) ^ k * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ)
  have hfA : Summable (fun m => ‖fA m‖) := summable_norm_thetaA_terms hτ
  have hfB : Summable (fun k => ‖fB k‖) := summable_norm_thetaB_terms hτ
  have hprod_norm : Summable (fun p : ℤ × ℤ => ‖fA p.1 * fB p.2‖) := by
    simpa only [norm_mul] using hfA.mul_of_nonneg hfB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℤ × ℤ => fA p.1 * fB p.2) := hprod_norm.of_norm
  have hmul : thetaA τ * thetaB τ = ∑' p : ℤ × ℤ, fA p.1 * fB p.2 := by
    rw [thetaA_eq_tsum hτ, thetaB_eq_tsum τ]
    exact hfA.of_norm.tsum_mul_tsum hfB.of_norm hprod
  -- Group `ℤ × ℤ` by `g p := ((2 * p.1 + 1)^2 + 4 * p.2^2).toNat - 1 : ℕ`.
  let g : ℤ × ℤ → ℕ := fun p => ((2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2).toNat - 1
  have hpos : ∀ p : ℤ × ℤ, 1 ≤ (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 := by
    intro p
    have h1 : 1 ≤ (2 * p.1 + 1) ^ 2 := by
      have hne : 2 * p.1 + 1 ≠ 0 := by omega
      have : 0 < (2 * p.1 + 1) ^ 2 := sq_pos_of_ne_zero hne
      omega
    nlinarith [sq_nonneg p.2]
  have hfiber_sum : ∀ j : ℕ,
      (∑' p : g ⁻¹' {j}, fA p.1.1 * fB p.1.2) =
      2 * (E1.LFunction (j + 1) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * τ) := by
    intro j
    let N := j + 1
    let S := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      (fun p : ℤ × ℤ => (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (N : ℤ))
    have hmem : ∀ p : ℤ × ℤ, p ∈ g ⁻¹' {j} ↔ p ∈ S := by
      intro p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g, S, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc]
      have hp1 := hpos p
      constructor
      · intro h
        have hEq : (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (N : ℤ) := by omega
        exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hEq⟩
      · rintro ⟨_, hEq⟩; omega
    have htsum_fin : (∑' p : g ⁻¹' {j}, fA p.1.1 * fB p.1.2) = ∑ p ∈ S, fA p.1 * fB p.2 := by
      rw [← Finset.tsum_subtype S (fun p => fA p.1 * fB p.2)]
      refine Equiv.tsum_eq (Equiv.subtypeEquivRight hmem) (fun p => fA p.1.1 * fB p.1.2)
    rw [htsum_fin]
    have hterm_eq : ∀ p ∈ S, fA p.1 * fB p.2 =
        ((((-1 : ℤ) ^ (p.1 + p.2).natAbs * (2 * p.1 + 1) : ℤ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℂ) * τ) := by
      intro p hp
      simp only [S, Finset.mem_filter] at hp
      dsimp only [fA, fB]
      have hsignC : (-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2 = (((-1 : ℤ) ^ (p.1 + p.2).natAbs : ℤ) : ℂ) := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        have hz : ∀ z : ℤ, (-1 : ℂ) ^ z = (((-1 : ℤ) ^ z.natAbs : ℤ) : ℂ) := by
          intro z
          rcases Int.natAbs_eq z with h | h
          · conv_lhs => rw [h]
            rw [zpow_natCast]; push_cast; rfl
          · conv_lhs => rw [h]
            rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]; push_cast; rfl
        exact hz (p.1 + p.2)
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * τ) *
          Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) ^ 2 * τ) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℂ) * τ) := by
        rw [← Complex.exp_add]
        congr 1
        have hN : (((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 + 4 * (p.2 : ℂ) ^ 2) = ((N : ℕ) : ℂ) := by
          exact_mod_cast hp.2
        linear_combination (2 * (Real.pi : ℂ) * Complex.I * τ) * hN
      calc (-1 : ℂ) ^ p.1 * ((2 * p.1 + 1 : ℤ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * τ) *
            ((-1 : ℂ) ^ p.2 * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) ^ 2 * τ))
          = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) * ((2 * p.1 + 1 : ℤ) : ℂ) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * τ) *
               Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) ^ 2 * τ)) := by ring
        _ = (((-1 : ℤ) ^ (p.1 + p.2).natAbs * (2 * p.1 + 1) : ℤ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℂ) * τ) := by
            rw [hsignC, hexp]; push_cast; ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← Int.cast_sum,
      sum_odd_even_fiber_eq_two_cTheta N, ← LFunction_E1_eq_cTheta N (by omega)]
    dsimp only [N]; push_cast; ring
  have hgrouped : ∑' p : ℤ × ℤ, fA p.1 * fB p.2 = ∑' j : ℕ, ∑' p : g ⁻¹' {j}, fA p.1.1 * fB p.1.2 :=
    (hprod.hasSum.tsum_fiberwise g).tsum_eq.symm
  unfold thetaE1
  rw [show (1 / 2 : ℂ) * thetaA τ * thetaB τ = (1 / 2 : ℂ) * (thetaA τ * thetaB τ) by ring,
    hmul, hgrouped, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [hfiber_sum j]; ring

/-- Summability of the `thetaE1` Fourier series for `0 < τ.im`. -/
theorem summable_thetaE1_terms {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun j : ℕ =>
      (E1.LFunction (j + 1) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * τ)) := by
  let fA : ℤ → ℂ := fun m =>
    (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ)
  let fB : ℤ → ℂ := fun k =>
    (-1 : ℂ) ^ k * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ)
  have hfA : Summable (fun m => ‖fA m‖) := summable_norm_thetaA_terms hτ
  have hfB : Summable (fun k => ‖fB k‖) := summable_norm_thetaB_terms hτ
  have hprod_norm : Summable (fun p : ℤ × ℤ => ‖fA p.1 * fB p.2‖) := by
    simpa only [norm_mul] using hfA.mul_of_nonneg hfB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℤ × ℤ => fA p.1 * fB p.2) := hprod_norm.of_norm
  let g : ℤ × ℤ → ℕ := fun p => ((2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2).toNat - 1
  have hsum_fib := ((hprod.hasSum.tsum_fiberwise g).summable).mul_left (1 / 2 : ℂ)
  -- Each fiber is `2 * E1.LFunction (j + 1) * exp(...)`.
  have hpos : ∀ p : ℤ × ℤ, 1 ≤ (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 := by
    intro p
    have h1 : 1 ≤ (2 * p.1 + 1) ^ 2 := by
      have : 0 < (2 * p.1 + 1) ^ 2 := sq_pos_of_ne_zero (by omega)
      omega
    nlinarith [sq_nonneg p.2]
  refine hsum_fib.congr fun j => ?_
  let N := j + 1
  let S := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
    (fun p : ℤ × ℤ => (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (N : ℤ))
  have hmem : ∀ p : ℤ × ℤ, p ∈ g ⁻¹' {j} ↔ p ∈ S := by
    intro p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, g, S, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    have hp1 := hpos p
    constructor
    · intro h
      have hEq : (2 * p.1 + 1) ^ 2 + 4 * p.2 ^ 2 = (N : ℤ) := by omega
      exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hEq⟩
    · rintro ⟨_, hEq⟩; omega
  have htsum_fin : (∑' p : g ⁻¹' {j}, fA p.1.1 * fB p.1.2) = ∑ p ∈ S, fA p.1 * fB p.2 := by
    rw [← Finset.tsum_subtype S (fun p => fA p.1 * fB p.2)]
    exact Equiv.tsum_eq (Equiv.subtypeEquivRight hmem) (fun p => fA p.1.1 * fB p.1.2)
  rw [htsum_fin]
  have hterm_eq : ∀ p ∈ S, fA p.1 * fB p.2 =
      ((((-1 : ℤ) ^ (p.1 + p.2).natAbs * (2 * p.1 + 1) : ℤ) : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℂ) * τ) := by
    intro p hp
    simp only [S, Finset.mem_filter] at hp
    dsimp only [fA, fB]
    have hsignC : (-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2 = (((-1 : ℤ) ^ (p.1 + p.2).natAbs : ℤ) : ℂ) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have hz : ∀ z : ℤ, (-1 : ℂ) ^ z = (((-1 : ℤ) ^ z.natAbs : ℤ) : ℂ) := by
        intro z
        rcases Int.natAbs_eq z with h | h
        · conv_lhs => rw [h]
          rw [zpow_natCast]; push_cast; rfl
        · conv_lhs => rw [h]
          rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]; push_cast; rfl
      exact hz (p.1 + p.2)
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * τ) *
        Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) ^ 2 * τ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℂ) * τ) := by
      rw [← Complex.exp_add]; congr 1
      have hN : (((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 + 4 * (p.2 : ℂ) ^ 2) = ((N : ℕ) : ℂ) := by
        exact_mod_cast hp.2
      linear_combination (2 * (Real.pi : ℂ) * Complex.I * τ) * hN
    calc (-1 : ℂ) ^ p.1 * ((2 * p.1 + 1 : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * τ) *
          ((-1 : ℂ) ^ p.2 * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) ^ 2 * τ))
        = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) * ((2 * p.1 + 1 : ℤ) : ℂ) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * τ) *
             Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) ^ 2 * τ)) := by ring
      _ = (((-1 : ℤ) ^ (p.1 + p.2).natAbs * (2 * p.1 + 1) : ℤ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℂ) * τ) := by
          rw [hsignC, hexp]; push_cast; ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← Int.cast_sum,
    sum_odd_even_fiber_eq_two_cTheta N, ← LFunction_E1_eq_cTheta N (by omega)]
  dsimp only [N]; push_cast; ring

/-- Finite-fiber identity for the 45°-rotated Atkin-Lehner sum:
`∑_{a ≡ 3 (mod 4), b odd, a^2 + b^2 = 2N} a = -2 * cTheta N`. -/
theorem sum_atkin_lehner_fiber_eq_neg_two_cTheta (N : ℕ) :
    ∑ p ∈ (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) ×ˢ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).filter
        (fun p : ℤ × ℤ => (4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 = 2 * (N : ℤ)),
      (4 * p.1 - 1 : ℤ) = -2 * cTheta N := by
  let S := (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) ×ˢ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).filter
    (fun p : ℤ × ℤ => (4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 = 2 * (N : ℤ))
  -- Map `p = (n, m)` to `((a+b)/2, (a-b)/2)` where `a = 4n - 1, b = 2m - 1`:
  -- Then `u + v = a ≡ 3 (mod 4)` and `u^2 + v^2 = N`.
  -- Either `u` is odd and `v` is even (so `⟨-u, -v⟩ ∈ primaryNormSet N`, label `false`),
  -- or `u` is even and `v` is odd (so `⟨-v, -u⟩ ∈ primaryNormSet N`, label `true`).
  -- And `a = u + v = -α.re - α.im` in BOTH cases!!
  have hbij : ∑ p ∈ S, (4 * p.1 - 1 : ℤ) =
      ∑ q ∈ primaryNormSet N ×ˢ ({false, true} : Finset Bool), -(q.1.re + q.1.im) := by
    refine Finset.sum_bij
      (fun p _ =>
        let u := 2 * p.1 + p.2 - 1
        let v := 2 * p.1 - p.2
        if u % 2 = 1 then (⟨-u, -v⟩, false) else (⟨-v, -u⟩, true))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Finset.mem_product, mem_primaryNormSet]
      dsimp only
      have hsq : (2 * p.1 + p.2 - 1) ^ 2 + (2 * p.1 - p.2) ^ 2 = (N : ℤ) := by
        linarith [hp.2]
      split_ifs with hu
      · refine ⟨⟨?_, ?_⟩, by simp⟩
        · change (-(2 * p.1 + p.2 - 1)) % 2 = 1 ∧ (-(2 * p.1 - p.2)) % 2 = 0 ∧
            (-(2 * p.1 + p.2 - 1) + -(2 * p.1 - p.2)) % 4 = 1
          omega
        · change (-(2 * p.1 + p.2 - 1)) * (-(2 * p.1 + p.2 - 1)) -
            (-1) * (-(2 * p.1 - p.2)) * (-(2 * p.1 - p.2)) = (N : ℤ)
          linarith
      · refine ⟨⟨?_, ?_⟩, by simp⟩
        · change (-(2 * p.1 - p.2)) % 2 = 1 ∧ (-(2 * p.1 + p.2 - 1)) % 2 = 0 ∧
            (-(2 * p.1 - p.2) + -(2 * p.1 + p.2 - 1)) % 4 = 1
          omega
        · change (-(2 * p.1 - p.2)) * (-(2 * p.1 - p.2)) -
            (-1) * (-(2 * p.1 + p.2 - 1)) * (-(2 * p.1 + p.2 - 1)) = (N : ℤ)
          linarith
    · intro p₁ _ p₂ _ h
      dsimp only at h
      split_ifs at h with h1 h2
      · have hre := congrArg (fun x : GaussianInt × Bool => x.1.re) h
        have him := congrArg (fun x : GaussianInt × Bool => x.1.im) h
        dsimp at hre him; exact Prod.ext (by omega) (by omega)
      · exact absurd (congrArg Prod.snd h) (by simp)
      · exact absurd (congrArg Prod.snd h) (by simp)
      · have hre := congrArg (fun x : GaussianInt × Bool => x.1.re) h
        have him := congrArg (fun x : GaussianInt × Bool => x.1.im) h
        dsimp at hre him; exact Prod.ext (by omega) (by omega)
    · intro q hq
      rcases q with ⟨α, b⟩
      rw [Finset.mem_product, mem_primaryNormSet] at hq
      rcases hq with ⟨⟨⟨hα1, hα2, hα4⟩, hnorm⟩, _⟩
      dsimp only at hα1 hα2 hα4 hnorm
      have hsq : α.re ^ 2 + α.im ^ 2 = (N : ℤ) := by
        rw [← hnorm]; change _ = α.re * α.re - (-1) * α.im * α.im; ring
      cases b
      · -- `u = -α.re`, `v = -α.im`: `4n - 1 = -(α.re + α.im)`, `2m - 1 = -(α.re - α.im)`.
        let n := (1 - α.re - α.im) / 4
        let m := (1 - α.re + α.im) / 2
        refine ⟨(n, m), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have h4n : 4 * n - 1 = -(α.re + α.im) := by dsimp [n]; omega
          have h2m : 2 * m - 1 = -(α.re - α.im) := by dsimp [m]; omega
          have hNsq : (4 * n - 1) ^ 2 + (2 * m - 1) ^ 2 = 2 * (N : ℤ) := by
            rw [h4n, h2m]; linarith
          refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hNsq⟩
        · dsimp only
          have h4n : 4 * n - 1 = -(α.re + α.im) := by dsimp [n]; omega
          have h2m : 2 * m - 1 = -(α.re - α.im) := by dsimp [m]; omega
          have hu : (2 * n + m - 1) % 2 = 1 := by omega
          simp only [hu, ↓reduceIte]
          ext
          · dsimp; omega
          · dsimp; omega
          · rfl
      · -- `u = -α.im`, `v = -α.re`: `4n - 1 = -(α.re + α.im)`, `2m - 1 = α.re - α.im`.
        let n := (1 - α.re - α.im) / 4
        let m := (1 + α.re - α.im) / 2
        refine ⟨(n, m), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have h4n : 4 * n - 1 = -(α.re + α.im) := by dsimp [n]; omega
          have h2m : 2 * m - 1 = α.re - α.im := by dsimp [m]; omega
          have hNsq : (4 * n - 1) ^ 2 + (2 * m - 1) ^ 2 = 2 * (N : ℤ) := by
            rw [h4n, h2m]; linarith
          refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hNsq⟩
        · dsimp only
          have h4n : 4 * n - 1 = -(α.re + α.im) := by dsimp [n]; omega
          have h2m : 2 * m - 1 = α.re - α.im := by dsimp [m]; omega
          have hu : ¬ ((2 * n + m - 1) % 2 = 1) := by omega
          simp only [hu, ↓reduceIte]
          ext
          · dsimp; omega
          · dsimp; omega
          · rfl
    · intro p _
      dsimp only
      split_ifs <;> dsimp <;> ring
  rw [hbij, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_pair (by decide : false ≠ true), nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_im_primaryNormSet,
    add_zero]
  simp only [cTheta]; ring

/-- **Atkin-Lehner functional equation**: `thetaE1 (-1 / (32 * τ)) = -32 * τ^2 * thetaE1 τ`. -/
theorem thetaE1_atkin_lehner {τ : ℂ} (hτ : 0 < τ.im) :
    thetaE1 (-1 / (32 * τ)) = -32 * τ ^ 2 * thetaE1 τ := by
  have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ
  have h4τ : 0 < (4 * τ).im := by rw [show (4 * τ).im = 4 * τ.im by simp]; linarith
  have h16τ : 0 < (16 * τ).im := by rw [show (16 * τ).im = 16 * τ.im by simp]; linarith
  -- Apply `jacobiTheta₂_functional_equation` to `thetaB (-1 / (32 * τ)) = jacobiTheta₂ (1/2) (-1/(4*τ))`.
  have hB : thetaB (-1 / (32 * τ)) =
      1 / (-Complex.I * (-1 / (4 * τ))) ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, Complex.exp ((Real.pi : ℂ) * Complex.I * ((2 * m - 1 : ℤ) : ℂ) ^ 2 * τ) := by
    unfold thetaB
    rw [show 8 * (-1 / (32 * τ)) = -1 / (4 * τ) by field_simp [hτ0]; ring]
    rw [jacobiTheta₂_functional_equation (1 / 2) (-1 / (4 * τ))]
    rw [mul_assoc]
    congr 1
    have hdiv1 : (1 / 2 : ℂ) / (-1 / (4 * τ)) = -2 * τ := by field_simp [hτ0]; ring
    have hdiv2 : -1 / (-1 / (4 * τ)) = 4 * τ := by field_simp [hτ0]
    have hexp0 : -(Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) ^ 2 / (-1 / (4 * τ)) =
        (Real.pi : ℂ) * Complex.I * τ := by field_simp [hτ0]; ring
    rw [hdiv1, hdiv2, hexp0]
    unfold jacobiTheta₂ jacobiTheta₂_term
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  -- Apply `jacobiTheta₂'_functional_equation` to `jacobiTheta₂' (1/4) (-1 / (16 * τ))`.
  have hA : thetaA (-1 / (32 * τ)) =
      1 / (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ) * (4 * Complex.I * τ) *
        ∑' n : ℤ, ((4 * n - 1 : ℤ) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ) := by
    unfold thetaA
    rw [show 2 * (-1 / (32 * τ)) = -1 / (16 * τ) by field_simp [hτ0]; ring]
    rw [jacobiTheta₂'_functional_equation (1 / 4) (-1 / (16 * τ))]
    have hdiv1 : (1 / 4 : ℂ) / (-1 / (16 * τ)) = -4 * τ := by field_simp [hτ0]; ring
    have hdiv2 : -1 / (-1 / (16 * τ)) = 16 * τ := by field_simp [hτ0]
    have hexp0 : -(Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ) ^ 2 / (-1 / (16 * τ)) =
        (Real.pi : ℂ) * Complex.I * τ := by field_simp [hτ0]; ring
    rw [hdiv1, hdiv2, hexp0]
    have hsum1 := (summable_jacobiTheta₂'_term_iff (-4 * τ) (16 * τ)).mpr h16τ
    have hsum2 := ((summable_jacobiTheta₂_term_iff (-4 * τ) (16 * τ)).mpr h16τ).mul_left
      (2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ))
    have hdiff : Complex.exp ((Real.pi : ℂ) * Complex.I * τ) *
        (jacobiTheta₂' (-4 * τ) (16 * τ) -
          2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ) * jacobiTheta₂ (-4 * τ) (16 * τ)) =
        ((Real.pi : ℂ) * Complex.I / 2) *
          ∑' n : ℤ, ((4 * n - 1 : ℤ) : ℂ) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ) := by
      unfold jacobiTheta₂' jacobiTheta₂
      rw [← tsum_mul_left, ← hsum1.tsum_sub hsum2, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      dsimp only [jacobiTheta₂'_term, jacobiTheta₂_term]
      have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I * τ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (-4 * τ) +
            (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (16 * τ)) =
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp ((Real.pi : ℂ) * Complex.I * τ) *
            (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (-4 * τ) +
                (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (16 * τ)) -
             2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (-4 * τ) +
                (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (16 * τ)))
          = ((Real.pi : ℂ) * Complex.I / 2) * ((4 * n - 1 : ℤ) : ℂ) *
              (Complex.exp ((Real.pi : ℂ) * Complex.I * τ) *
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (-4 * τ) +
                (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (16 * τ))) := by push_cast; ring
        _ = ((Real.pi : ℂ) * Complex.I / 2) * (((4 * n - 1 : ℤ) : ℂ) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ)) := by
            rw [hexp]; ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc -(1 / (2 * (Real.pi : ℂ))) *
          (1 / (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * τ) / (-1 / (16 * τ)) *
            (jacobiTheta₂' (-4 * τ) (16 * τ) -
              2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ) * jacobiTheta₂ (-4 * τ) (16 * τ)))
        = -(1 / (2 * (Real.pi : ℂ))) *
            (1 / (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ)) / (-1 / (16 * τ)) *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * τ) *
              (jacobiTheta₂' (-4 * τ) (16 * τ) -
                2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ) * jacobiTheta₂ (-4 * τ) (16 * τ))) := by ring
      _ = -(1 / (2 * (Real.pi : ℂ))) *
            (1 / (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ)) / (-1 / (16 * τ)) *
            (((Real.pi : ℂ) * Complex.I / 2) *
              ∑' n : ℤ, ((4 * n - 1 : ℤ) : ℂ) *
                Complex.exp ((Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ)) := by rw [hdiff]
      _ = 1 / (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ) * (4 * Complex.I * τ) *
            ∑' n : ℤ, ((4 * n - 1 : ℤ) : ℂ) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ) := by
          field_simp [hpi, hτ0]; ring
  -- Combine the two `cpow (1/2)` factors:
  have hcpow : (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ) *
      (-Complex.I * (-1 / (4 * τ))) ^ (1 / 2 : ℂ) = Complex.I / (8 * τ) := by
    let w : ℂ := -Complex.I * (-1 / (4 * τ))
    have hw_eq : -Complex.I * (-1 / (16 * τ)) = ((1 / 4 : ℝ) : ℂ) * w := by
      dsimp only [w]; push_cast; field_simp [hτ0]; ring
    have hw_ne : w ≠ 0 := by
      dsimp only [w]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hτ0))
    have hsplit_cpow : (((1 / 4 : ℝ) : ℂ) * w) ^ (1 / 2 : ℂ) =
        ((1 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hw_ne),
        Complex.cpow_def_of_ne_zero (by norm_num : ((1 / 4 : ℝ) : ℂ) ≠ 0),
        Complex.cpow_def_of_ne_zero hw_ne,
        Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4) hw_ne, add_mul, Complex.exp_add,
        Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [hw_eq, hsplit_cpow]
    have h14 : ((1 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
        rw [← Real.sqrt_eq_rpow]; norm_num
      rw [this]
    rw [h14, mul_assoc, ← Complex.cpow_add _ _ hw_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      Complex.cpow_one]
    dsimp only [w]; field_simp [hτ0]; norm_num
  -- Now evaluate the double series via `tsum_fiberwise`!
  let sA : ℤ → ℂ := fun n =>
    ((4 * n - 1 : ℤ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ)
  let sB : ℤ → ℂ := fun m =>
    Complex.exp ((Real.pi : ℂ) * Complex.I * ((2 * m - 1 : ℤ) : ℂ) ^ 2 * τ)
  have hsA : Summable (fun n => ‖sA n‖) := by
    have h1 : Summable (fun n : ℤ => ‖(n : ℂ)‖ * Real.exp (-Real.pi * τ.im * (n : ℝ) ^ 2)) := by
      have h := summable_pow_mul_jacobiTheta₂_term_bound 0 hτ 1
      refine h.congr fun n => ?_
      simp only [pow_one, Complex.norm_intCast, mul_zero]
      congr 1
      · exact Int.cast_abs
      · congr 1; ring
    have hinj : Function.Injective (fun n : ℤ => 4 * n - 1) := fun a b h => by dsimp at h; omega
    refine (h1.comp_injective hinj).congr fun n => ?_
    dsimp only [sA, Function.comp_apply]
    rw [norm_mul]
    have harg : (Real.pi : ℂ) * Complex.I * ((4 * n - 1 : ℤ) : ℂ) ^ 2 * τ =
        (((Real.pi * ((4 * n - 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * τ) := by push_cast; ring
    rw [harg, norm_cexp_real_mul_I_mul]
    congr 2; ring
  have hsB : Summable (fun m => ‖sB m‖) := by
    have h1 : Summable (fun m : ℤ => Real.exp (-Real.pi * τ.im * (m : ℝ) ^ 2)) := by
      have h := summable_pow_mul_jacobiTheta₂_term_bound 0 hτ 0
      refine h.congr fun m => ?_
      simp only [pow_zero, one_mul]; congr 1; ring
    have hinj : Function.Injective (fun m : ℤ => 2 * m - 1) := fun a b h => by dsimp at h; omega
    refine (h1.comp_injective hinj).congr fun m => ?_
    dsimp only [sB, Function.comp_apply]
    have harg : (Real.pi : ℂ) * Complex.I * ((2 * m - 1 : ℤ) : ℂ) ^ 2 * τ =
        (((Real.pi * ((2 * m - 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * τ) := by push_cast; ring
    rw [harg, norm_cexp_real_mul_I_mul]
    congr 1; ring
  have hprod_norm : Summable (fun p : ℤ × ℤ => ‖sA p.1 * sB p.2‖) := by
    simpa only [norm_mul] using hsA.mul_of_nonneg hsB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℤ × ℤ => sA p.1 * sB p.2) := hprod_norm.of_norm
  have hmul_s : (∑' n : ℤ, sA n) * (∑' m : ℤ, sB m) = -2 * thetaE1 τ := by
    rw [hsA.of_norm.tsum_mul_tsum hsB.of_norm hprod]
    let g : ℤ × ℤ → ℕ := fun p => (((4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2) / 2).toNat - 1
    have hge2 : ∀ p : ℤ × ℤ, 2 ≤ (4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 ∧
        ((4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2) % 2 = 0 := by
      intro p
      have h1 : 1 ≤ (4 * p.1 - 1) ^ 2 := by
        have : 0 < (4 * p.1 - 1) ^ 2 := sq_pos_of_ne_zero (by omega); omega
      have h2 : 1 ≤ (2 * p.2 - 1) ^ 2 := by
        have : 0 < (2 * p.2 - 1) ^ 2 := sq_pos_of_ne_zero (by omega); omega
      refine ⟨by omega, ?_⟩
      have : (4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 =
          2 * (8 * p.1 ^ 2 - 4 * p.1 + 2 * p.2 ^ 2 - 2 * p.2 + 1) := by ring
      omega
    rw [(hprod.hasSum.tsum_fiberwise g).tsum_eq.symm, thetaE1_eq_tsum hτ, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    let N := j + 1
    let S := (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) ×ˢ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).filter
      (fun p : ℤ × ℤ => (4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 = 2 * (N : ℤ))
    have hmem : ∀ p : ℤ × ℤ, p ∈ g ⁻¹' {j} ↔ p ∈ S := by
      intro p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g, S, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc]
      rcases hge2 p with ⟨hge, hev⟩
      constructor
      · intro h
        have hEq : (4 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 = 2 * (N : ℤ) := by omega
        exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hEq⟩
      · rintro ⟨_, hEq⟩; omega
    have htsum_fin : (∑' p : g ⁻¹' {j}, sA p.1.1 * sB p.1.2) = ∑ p ∈ S, sA p.1 * sB p.2 := by
      rw [← Finset.tsum_subtype S (fun p => sA p.1 * sB p.2)]
      exact Equiv.tsum_eq (Equiv.subtypeEquivRight hmem) (fun p => sA p.1.1 * sB p.1.2)
    rw [htsum_fin]
    have hterm_eq : ∀ p ∈ S, sA p.1 * sB p.2 =
        ((4 * p.1 - 1 : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℂ) * τ) := by
      intro p hp
      simp only [S, Finset.mem_filter] at hp
      dsimp only [sA, sB]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      have hN : (((4 * p.1 - 1 : ℤ) : ℂ) ^ 2 + ((2 * p.2 - 1 : ℤ) : ℂ) ^ 2) = 2 * ((N : ℕ) : ℂ) := by
        exact_mod_cast hp.2
      linear_combination ((Real.pi : ℂ) * Complex.I * τ) * hN
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← Int.cast_sum,
      sum_atkin_lehner_fiber_eq_neg_two_cTheta N, ← LFunction_E1_eq_cTheta N (by omega)]
    dsimp only [N]; push_cast; ring
  unfold thetaE1
  rw [hA, hB]
  have hne1 : (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hτ0))))
  have hne2 : (-Complex.I * (-1 / (4 * τ))) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hτ0))))
  calc (1 / 2 : ℂ) *
        (1 / (-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ) * (4 * Complex.I * τ) * ∑' n, sA n) *
        (1 / (-Complex.I * (-1 / (4 * τ))) ^ (1 / 2 : ℂ) * ∑' m, sB m)
      = (2 * Complex.I * τ) /
          ((-Complex.I * (-1 / (16 * τ))) ^ (1 / 2 : ℂ) *
           (-Complex.I * (-1 / (4 * τ))) ^ (1 / 2 : ℂ)) *
          ((∑' n, sA n) * (∑' m, sB m)) := by
        field_simp [hne1, hne2]; ring
    _ = (2 * Complex.I * τ) / (Complex.I / (8 * τ)) * (-2 * thetaE1 τ) := by
        rw [hcpow, hmul_s]
    _ = -32 * τ ^ 2 * thetaE1 τ := by
        field_simp [Complex.I_ne_zero, hτ0]; ring

/-- On the positive imaginary axis `τ = I * y` (`y > 0`), `thetaE1 (I * y)` is real and strictly positive. -/
theorem thetaE1_imag_pos {y : ℝ} (hy : 0 < y) :
    (thetaE1 (Complex.I * (y : ℂ))).im = 0 ∧ 0 < (thetaE1 (Complex.I * (y : ℂ))).re := by
  -- First prove for `y ≥ 1/6` by direct tail bounds on `thetaA` and `thetaB`.
  have hge : ∀ t : ℝ, (1 / 6 : ℝ) ≤ t →
      (thetaE1 (Complex.I * (t : ℂ))).im = 0 ∧ 0 < (thetaE1 (Complex.I * (t : ℂ))).re := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hτ : 0 < (Complex.I * (t : ℂ)).im := by simp [ht0]
    -- `thetaB (I * t)` is real and `> 0`.
    have hB_real : thetaB (Complex.I * (t : ℂ)) =
        ((∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-8 * Real.pi * (k : ℝ) ^ 2 * t) : ℝ) : ℂ) := by
      rw [thetaB_eq_tsum, Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_exp]
      congr 2
      have : 8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * (t : ℂ)) =
          ((-8 * Real.pi * (k : ℝ) ^ 2 * t : ℝ) : ℂ) := by
        push_cast
        calc 8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * (t : ℂ))
            = 8 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (k : ℂ) ^ 2 * (t : ℂ) := by ring
          _ = -8 * (Real.pi : ℂ) * (k : ℂ) ^ 2 * (t : ℂ) := by rw [Complex.I_mul_I]; ring
      exact this
    have hB_pos : 0 < ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-8 * Real.pi * (k : ℝ) ^ 2 * t) := by
      have hsumR : Summable (fun k : ℤ => (-1 : ℝ) ^ k * Real.exp (-8 * Real.pi * (k : ℝ) ^ 2 * t)) := by
        have h := summable_norm_thetaB_terms hτ
        refine Summable.of_norm (h.congr fun k => ?_)
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have harg : 8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * (t : ℂ)) =
            (((8 * Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * (Complex.I * (t : ℂ))) := by push_cast; ring
        rw [harg, norm_cexp_real_mul_I_mul]
        simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
        congr 1; ring
      -- Split `ℤ` as `Unit ⊕ (ℕ ⊕ ℕ)` (`0`, `+(n+1)`, `-(n+1)`).
      have hsplit : ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-8 * Real.pi * (k : ℝ) ^ 2 * t) =
          1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) := by
        let fR : ℤ → ℝ := fun k => (-1 : ℝ) ^ k * Real.exp (-8 * Real.pi * (k : ℝ) ^ 2 * t)
        have h0val : fR 0 = 1 := by simp [fR]
        have hpos_eq : (∑' n : ℕ, fR ((n + 1 : ℕ) : ℤ)) =
            ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) :=
          tsum_congr fun n => by
            dsimp only [fR]
            rw [zpow_natCast]; push_cast; rfl
        have hneg_eq : (∑' n : ℕ, fR (-((n + 1 : ℕ) : ℤ))) =
            ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) :=
          tsum_congr fun n => by
            dsimp only [fR]
            rw [zpow_neg, neg_one_zpow_neg_R, zpow_natCast]
            push_cast; congr 2; ring
        change ∑' k : ℤ, fR k = _
        rw [tsum_int_split_zero (f := fR) hsumR, h0val, hpos_eq, hneg_eq]; ring
      rw [hsplit]
      -- Bound `|∑_{n ≥ 0} (-1)^(n+1) exp(-8π (n+1)^2 t)| ≤ ∑_{n ≥ 0} (1/4)^(n+1) = 1/3 < 1/2`.
      have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
        have h1 : (4 : ℝ) ≤ Real.exp 4 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) ≤ 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := by gcongr
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h1
      have hterm_le : ∀ n : ℕ, ‖(-1 : ℝ) ^ (n + 1) * Real.exp (-8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t)‖ ≤
          (1 / 4 : ℝ) ^ (n + 1) := by
        intro n
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have h8pit : (4 : ℝ) ≤ 8 * Real.pi * t := by nlinarith
        have hexp_le : -8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t ≤ (-4 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
          nlinarith
        calc Real.exp (-8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t)
            ≤ Real.exp ((-4 : ℝ) * ((n + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hexp_le
          _ = (Real.exp (-4 : ℝ)) ^ (n + 1) := by rw [mul_comm, Real.exp_nat_mul]
          _ ≤ (1 / 4 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp4 _
      have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) :=
        (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 4) |>.congr
          fun n => by rw [pow_succ']
      have htail_le : ‖∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t)‖ ≤
          ∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 1) :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom) |>.trans
          (Summable.tsum_le_tsum hterm_le
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom) hgeom)
      have hgeom_val : ∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 1) = 1 / 3 := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [hgeom_val, Real.norm_eq_abs] at htail_le
      linarith [neg_abs_le (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-8 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t))]
    -- `thetaA (I * t)` is real and `> 0`.
    have hA_real : thetaA (Complex.I * (t : ℂ)) =
        ((∑' m : ℤ, (-1 : ℝ) ^ m * ((2 * m + 1 : ℤ) : ℝ) *
          Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * t) : ℝ) : ℂ) := by
      rw [thetaA_eq_tsum hτ, Complex.ofReal_tsum]
      refine tsum_congr fun m => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_intCast, Complex.ofReal_exp]
      congr 2
      have : 2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (Complex.I * (t : ℂ)) =
          ((-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * t : ℝ) : ℂ) := by
        push_cast
        calc 2 * (Real.pi : ℂ) * Complex.I * (2 * (m : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ))
            = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (2 * (m : ℂ) + 1) ^ 2 * (t : ℂ) := by ring
          _ = -2 * (Real.pi : ℂ) * (2 * (m : ℂ) + 1) ^ 2 * (t : ℂ) := by rw [Complex.I_mul_I]; ring
      exact this
    have hA_pos : 0 < ∑' m : ℤ, (-1 : ℝ) ^ m * ((2 * m + 1 : ℤ) : ℝ) *
        Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * t) := by
      have hsumR : Summable (fun m : ℤ => (-1 : ℝ) ^ m * ((2 * m + 1 : ℤ) : ℝ) *
          Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * t)) := by
        have h := summable_norm_thetaA_terms hτ
        refine Summable.of_norm (h.congr fun m => ?_)
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_intCast, Real.norm_eq_abs]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (Complex.I * (t : ℂ)) =
            (((2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * (Complex.I * (t : ℂ))) := by push_cast; ring
        rw [harg, norm_cexp_real_mul_I_mul]
        simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
        congr 2; ring
      -- Pair `m ≥ 0` with `-m - 1`: identical terms!
      let fA_R : ℤ → ℝ := fun m => (-1 : ℝ) ^ m * ((2 * m + 1 : ℤ) : ℝ) *
        Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * t)
      let e : ℕ ⊕ ℕ ≃ ℤ :=
        { toFun := Sum.elim (fun n => (n : ℤ)) (fun n => -((n : ℤ) + 1))
          invFun := fun m => if 0 ≤ m then Sum.inl m.toNat else Sum.inr ((-m - 1).toNat)
          left_inv := fun s => by
            rcases s with n | n
            · simp
            · simp; omega
          right_inv := fun m => by
            dsimp only
            split_ifs
            · dsimp; omega
            · dsimp; omega }
      have hnat_f : Summable (fun n : ℕ => fA_R (n : ℤ)) :=
        hsumR.comp_injective (fun a b h => by omega)
      have hneg_f : Summable (fun n : ℕ => fA_R (-((n : ℤ) + 1))) :=
        hsumR.comp_injective (fun a b h => by omega)
      have hnat : Summable (fun n : ℕ => (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) *
          Real.exp (-2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ 2 * t)) :=
        hnat_f.congr fun n => by dsimp [fA_R]; rw [zpow_natCast]; push_cast; rfl
      have hsymm : ∀ n : ℕ, fA_R (-((n : ℤ) + 1)) =
          (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) *
            Real.exp (-2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) := by
        intro n
        dsimp only [fA_R]
        rw [zpow_neg, neg_one_zpow_neg_R, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, zpow_natCast]
        push_cast
        have hsq : (2 * -((n : ℝ) + 1) + 1) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 := by ring
        rw [hsq]; ring
      have hfold : ∑' m : ℤ, fA_R m =
          2 * ∑' n : ℕ, (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) *
            Real.exp (-2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) := by
        have hcomp : fA_R ∘ e = Sum.elim (fun n : ℕ => fA_R (n : ℤ)) (fun n : ℕ => fA_R (-((n : ℤ) + 1))) := by
          funext s; rcases s with n | n <;> rfl
        rw [← e.tsum_eq fA_R, show (fun x => fA_R (e x)) = fA_R ∘ e from rfl, hcomp,
          tsum_sum_elim hnat_f hneg_f]
        have h1 : (∑' n : ℕ, fA_R (n : ℤ)) =
            ∑' n : ℕ, (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) *
              Real.exp (-2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) :=
          tsum_congr fun n => by dsimp [fA_R]; rw [zpow_natCast]; push_cast; rfl
        have h2 : (∑' n : ℕ, fA_R (-((n : ℤ) + 1))) =
            ∑' n : ℕ, (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) *
              Real.exp (-2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) :=
          tsum_congr hsymm
        rw [h1, h2]; ring
      change 0 < ∑' m : ℤ, fA_R m
      rw [hfold, hnat.tsum_eq_zero_add]
      simp only [pow_zero, one_mul, mul_zero, zero_add, Nat.cast_one, one_pow, mul_one]
      -- Bound tail `|∑_{n ≥ 0} (-1)^(n+1) (2n+3) exp(-2π (2n+3)^2 t)| ≤ exp(-2π t) * (3/9) < exp(-2π t)`.
      have hexp7 : Real.exp (-7 : ℝ) ≤ 1 / 10 := by
        have h1 : (10 : ℝ) ≤ Real.exp 7 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (10 : ℝ) ≤ 2 ^ 7 := by norm_num
            _ ≤ (Real.exp 1) ^ 7 := by gcongr
            _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h1
      have hterm_le : ∀ n : ℕ,
          ‖(-1 : ℝ) ^ (n + 1) * ((2 * (n + 1) + 1 : ℕ) : ℝ) *
            Real.exp (-2 * Real.pi * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * t)‖ ≤
          Real.exp (-2 * Real.pi * t) * (3 * (1 / 10 : ℝ) ^ (n + 1)) := by
        intro n
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        have hlin : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * Real.exp ((n + 1 : ℕ) : ℝ) := by
          have hexp_ge : ((n + 1 : ℕ) : ℝ) + 1 ≤ Real.exp ((n + 1 : ℕ) : ℝ) :=
            Real.add_one_le_exp _
          push_cast at hexp_ge ⊢; linarith
        have h2pit : (1 : ℝ) ≤ 2 * Real.pi * t := by nlinarith
        have hquad : -2 * Real.pi * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * t ≤
            -2 * Real.pi * t + (-8 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
          have hdiff : ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 - 1 ≥ 8 * ((n + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith
          nlinarith
        calc ((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.exp (-2 * Real.pi * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * t)
            ≤ (3 * Real.exp ((n + 1 : ℕ) : ℝ)) * Real.exp (-2 * Real.pi * t + (-8 : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
              exact mul_le_mul hlin (Real.exp_le_exp.mpr hquad) (Real.exp_pos _).le (by positivity)
          _ = Real.exp (-2 * Real.pi * t) * (3 * Real.exp ((-7 : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
              rw [Real.exp_add]
              calc 3 * Real.exp ↑(n + 1) * (Real.exp (-2 * Real.pi * t) * Real.exp (-8 * ↑(n + 1)))
                  = Real.exp (-2 * Real.pi * t) * (3 * (Real.exp ↑(n + 1) * Real.exp (-8 * ↑(n + 1)))) := by ring
                _ = Real.exp (-2 * Real.pi * t) * (3 * Real.exp ((-7 : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
                    rw [← Real.exp_add]; congr 3; ring
          _ = Real.exp (-2 * Real.pi * t) * (3 * (Real.exp (-7 : ℝ)) ^ (n + 1)) := by
              rw [mul_comm (-7 : ℝ), Real.exp_nat_mul]
          _ ≤ Real.exp (-2 * Real.pi * t) * (3 * (1 / 10 : ℝ) ^ (n + 1)) := by
              gcongr
      have hgeom : Summable (fun n : ℕ => Real.exp (-2 * Real.pi * t) * (3 * (1 / 10 : ℝ) ^ (n + 1))) :=
        (((summable_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 10)).congr
          fun n => by rw [pow_succ']).mul_left 3 |>.mul_left _
      have htail_le : ‖∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ((2 * (n + 1) + 1 : ℕ) : ℝ) *
            Real.exp (-2 * Real.pi * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * t)‖ ≤
          ∑' n : ℕ, Real.exp (-2 * Real.pi * t) * (3 * (1 / 10 : ℝ) ^ (n + 1)) :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom) |>.trans
          (Summable.tsum_le_tsum hterm_le
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom) hgeom)
      have hgeom_val : ∑' n : ℕ, Real.exp (-2 * Real.pi * t) * (3 * (1 / 10 : ℝ) ^ (n + 1)) =
          Real.exp (-2 * Real.pi * t) * (1 / 3) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_mul_left, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      rw [hgeom_val, Real.norm_eq_abs] at htail_le
      have hexp_pos : 0 < Real.exp (-2 * Real.pi * t) := Real.exp_pos _
      linarith [neg_abs_le (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ((2 * (n + 1) + 1 : ℕ) : ℝ) *
        Real.exp (-2 * Real.pi * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * t))]
    unfold thetaE1
    rw [hA_real, hB_real]
    have hcast : (1 / 2 : ℂ) *
        ((∑' m : ℤ, (-1 : ℝ) ^ m * ((2 * m + 1 : ℤ) : ℝ) *
          Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * t) : ℝ) : ℂ) *
        ((∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-8 * Real.pi * (k : ℝ) ^ 2 * t) : ℝ) : ℂ) =
        (((1 / 2 : ℝ) *
          (∑' m : ℤ, (-1 : ℝ) ^ m * ((2 * m + 1 : ℤ) : ℝ) *
            Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * t)) *
          (∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-8 * Real.pi * (k : ℝ) ^ 2 * t)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by positivity⟩
  -- For `0 < y < 1/6`, apply Atkin-Lehner with `t = 1 / (32 * y) ≥ 1/6`!
  by_cases hy6 : (1 / 6 : ℝ) ≤ y
  · exact hge y hy6
  · let t : ℝ := 1 / (32 * y)
    have ht6 : (1 / 6 : ℝ) ≤ t := by
      dsimp only [t]
      rw [le_div_iff₀ (by linarith)]
      linarith
    have ht0 : 0 < t := by linarith
    have hτ : 0 < (Complex.I * (t : ℂ)).im := by simp [ht0]
    have hAL := thetaE1_atkin_lehner hτ
    have harg : -1 / (32 * (Complex.I * (t : ℂ))) = Complex.I * (y : ℂ) := by
      dsimp only [t]
      push_cast
      have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      field_simp [Complex.I_ne_zero, hyC]
      rw [Complex.I_sq]
    have hfac : -32 * (Complex.I * (t : ℂ)) ^ 2 = ((32 * t ^ 2 : ℝ) : ℂ) := by
      push_cast
      calc -32 * (Complex.I * (t : ℂ)) ^ 2 = -32 * (Complex.I * Complex.I) * (t : ℂ) ^ 2 := by ring
        _ = 32 * (t : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
    rw [harg, hfac] at hAL
    rcases hge t ht6 with ⟨him, hre⟩
    rw [hAL, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him]
    exact ⟨by ring, by nlinarith [sq_pos_of_pos ht0]⟩

/-! ### Part 3: Cusp exponential decay, uniform `O(y^(-3/2))` bound, and integrability -/

/-- Master Poisson-derivative bound from `jacobiTheta₂'_functional_equation`:
there is a universal constant `C₁ > 0` such that for all `α : ℝ` and `0 < t ≤ 1`,
`‖∑' m : ℤ, ((m : ℝ) - α) * Real.exp (-Real.pi * t * ((m : ℝ) - α) ^ 2)‖ ≤ C₁ * t ^ (-(3/2 : ℝ)) * Real.exp (-Real.pi / (2 * t))`. -/
theorem poisson_deriv_gaussian_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (α : ℝ) (t : ℝ), 0 < t → t ≤ 1 →
      |∑' m : ℤ, ((m : ℝ) - α) * Real.exp (-Real.pi * t * ((m : ℝ) - α) ^ 2)| ≤
        C₁ * t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi / (2 * t)) := by
  -- Universal constant `C₁ = ∑' n : ℤ, |(n : ℝ)| * Real.exp (-Real.pi / 2 * |n|) + 1`.
  have hgeom_sum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))) := by
    have h1 : ∀ n : ℕ, ‖((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))‖ ≤
        Real.exp (-1 / 2 * ((n + 1 : ℕ) : ℝ)) := by
      intro n
      rw [Real.norm_of_nonneg (by positivity)]
      have hlin : ((n + 1 : ℕ) : ℝ) ≤ Real.exp ((n + 1 : ℕ) : ℝ) := by
        linarith [Real.add_one_le_exp ((n + 1 : ℕ) : ℝ)]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))
          ≤ Real.exp ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ)) := by gcongr
        _ = Real.exp ((1 - Real.pi / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-1 / 2 * ((n + 1 : ℕ) : ℝ)) := by
            apply Real.exp_le_exp.mpr; nlinarith
    have hdom : Summable (fun n : ℕ => Real.exp (-1 / 2 * ((n + 1 : ℕ) : ℝ))) := by
      have hlt : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-1 / 2))).congr fun n => ?_
      rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; ring
    exact Summable.of_norm_bounded hdom h1
  let C₁ : ℝ := 2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))) + 1
  have hC₁_pos : 0 < C₁ := by
    have hnn : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ)) :=
      tsum_nonneg fun n => by positivity
    dsimp only [C₁]; linarith
  refine ⟨C₁, hC₁_pos, fun α t ht ht1 => ?_⟩
  -- Apply `jacobiTheta₂'_functional_equation (α : ℂ) (Complex.I * ((1 / t : ℝ) : ℂ))`.
  let τ : ℂ := Complex.I * ((1 / t : ℝ) : ℂ)
  have hτ_im : 0 < τ.im := by simp [τ, ht]
  have hfe := jacobiTheta₂'_functional_equation (α : ℂ) τ
  have hnegIτ : -Complex.I * τ = ((1 / t : ℝ) : ℂ) := by
    dsimp only [τ]
    calc -Complex.I * (Complex.I * ((1 / t : ℝ) : ℂ))
        = -(Complex.I * Complex.I) * ((1 / t : ℝ) : ℂ) := by ring
      _ = ((1 / t : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
  have hdiv1 : (α : ℂ) / τ = -Complex.I * (α : ℂ) * (t : ℂ) := by
    dsimp only [τ]; push_cast
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [Complex.I_ne_zero, htC]
    rw [Complex.I_sq]; ring
  have hdiv2 : -1 / τ = Complex.I * (t : ℂ) := by
    dsimp only [τ]; push_cast
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [Complex.I_ne_zero, htC]
    rw [Complex.I_sq]
  have hexp0 : -(Real.pi : ℂ) * Complex.I * (α : ℂ) ^ 2 / τ = ((-Real.pi * α ^ 2 * t : ℝ) : ℂ) := by
    dsimp only [τ]; push_cast
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [Complex.I_ne_zero, htC]
  have hcpow_val : (-Complex.I * τ) ^ (1 / 2 : ℂ) = (((1 / t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hnegIτ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 / t)]
  have hsum1 := (summable_jacobiTheta₂'_term_iff (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ))).mpr
    (by simp [ht])
  have hsum2 := ((summable_jacobiTheta₂_term_iff (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ))).mpr
    (by simp [ht])).mul_left (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ))
  -- Simplify RHS of `hfe` to `2 * π * t^(3/2) * ∑' m : ℤ, (m - α) * exp(-π t (m - α)^2)`.
  have hrhs : jacobiTheta₂' (α : ℂ) τ =
      ((2 * Real.pi * t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ((∑' m : ℤ, ((m : ℝ) - α) * Real.exp (-Real.pi * t * ((m : ℝ) - α) ^ 2) : ℝ) : ℂ) := by
    rw [hfe, hdiv1, hdiv2, hexp0, hcpow_val]
    have hdiff : Complex.exp ((-Real.pi * α ^ 2 * t : ℝ) : ℂ) *
        (jacobiTheta₂' (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ)) -
          2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) *
            jacobiTheta₂ (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ))) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          ((∑' m : ℤ, ((m : ℝ) - α) * Real.exp (-Real.pi * t * ((m : ℝ) - α) ^ 2) : ℝ) : ℂ) := by
      unfold jacobiTheta₂' jacobiTheta₂
      rw [← tsum_mul_left, ← hsum1.tsum_sub hsum2, ← tsum_mul_left, Complex.ofReal_tsum, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      dsimp only [jacobiTheta₂'_term, jacobiTheta₂_term]
      have hexp : Complex.exp ((-Real.pi * α ^ 2 * t : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-Complex.I * (α : ℂ) * (t : ℂ)) +
            (Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * (Complex.I * (t : ℂ))) =
          Complex.exp ((-Real.pi * t * ((m : ℝ) - α) ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.exp_add]; congr 1; push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (2 * (Real.pi : ℂ) * (m : ℂ) * (α : ℂ) * (t : ℂ) -
          (Real.pi : ℂ) * (m : ℂ) ^ 2 * (t : ℂ)) * (-hI2)
      calc Complex.exp ((-Real.pi * α ^ 2 * t : ℝ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-Complex.I * (α : ℂ) * (t : ℂ)) +
                (Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * (Complex.I * (t : ℂ))) -
             2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-Complex.I * (α : ℂ) * (t : ℂ)) +
                (Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * (Complex.I * (t : ℂ))))
          = 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (α : ℂ)) *
              (Complex.exp ((-Real.pi * α ^ 2 * t : ℝ) : ℂ) *
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-Complex.I * (α : ℂ) * (t : ℂ)) +
                (Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * (Complex.I * (t : ℂ)))) := by ring
        _ = 2 * (Real.pi : ℂ) * Complex.I *
              ((((m : ℝ) - α) * Real.exp (-Real.pi * t * ((m : ℝ) - α) ^ 2) : ℝ) : ℂ) := by
            rw [hexp]; push_cast; ring
    have hpre : 1 / (((1 / t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / τ * (2 * (Real.pi : ℂ) * Complex.I) =
        ((2 * Real.pi * t ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hrpow : (1 / t : ℝ) ^ (1 / 2 : ℝ) = (t ^ (1 / 2 : ℝ))⁻¹ := by
        rw [one_div, Real.inv_rpow ht.le]
      have h32 : t ^ (1 / 2 : ℝ) * t = t ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one ht.ne']; norm_num
      rw [hrpow]
      dsimp only [τ]
      push_cast
      have hne : ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne'
      rw [← h32]; push_cast
      field_simp [hne, Complex.I_ne_zero, htC]
    calc 1 / (((1 / t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp ((-Real.pi * α ^ 2 * t : ℝ) : ℂ) / τ *
          (jacobiTheta₂' (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ)) -
            2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) *
              jacobiTheta₂ (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ)))
        = 1 / (((1 / t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / τ *
            (Complex.exp ((-Real.pi * α ^ 2 * t : ℝ) : ℂ) *
              (jacobiTheta₂' (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ)) -
                2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) *
                  jacobiTheta₂ (-Complex.I * (α : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ)))) := by ring
      _ = 1 / (((1 / t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / τ *
            ((2 * (Real.pi : ℂ) * Complex.I) *
              ((∑' m : ℤ, ((m : ℝ) - α) * Real.exp (-Real.pi * t * ((m : ℝ) - α) ^ 2) : ℝ) : ℂ)) := by
            rw [hdiff]
      _ = ((2 * Real.pi * t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
            ((∑' m : ℤ, ((m : ℝ) - α) * Real.exp (-Real.pi * t * ((m : ℝ) - α) ^ 2) : ℝ) : ℂ) := by
            rw [← mul_assoc, hpre]
  -- Now bound `‖jacobiTheta₂' (α : ℂ) τ‖ ≤ 2 * π * C₁ * exp(-π / (2 * t))`!
  have hnorm_lhs : ‖jacobiTheta₂' (α : ℂ) τ‖ ≤ 2 * Real.pi * C₁ * Real.exp (-Real.pi / (2 * t)) := by
    unfold jacobiTheta₂'
    have hsum_norm : Summable (fun n : ℤ => ‖jacobiTheta₂'_term n (α : ℂ) τ‖) := by
      have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (show 0 < τ.im by exact hτ_im) 1
      have hdom : Summable (fun n : ℤ => (2 * Real.pi) * (|(n : ℝ)| * Real.exp (-Real.pi * τ.im * (n : ℝ) ^ 2))) :=
        (h.congr fun n => by
          simp only [pow_one, mul_zero, Int.cast_abs]
          congr 2; ring).mul_left (2 * Real.pi)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
      dsimp only [jacobiTheta₂'_term, jacobiTheta₂_term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.exp_add, norm_mul]
      have h1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ) =
            (((2 * Real.pi * (n : ℝ) * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ)‖ =
          Real.exp (-Real.pi * τ.im * (n : ℝ) ^ 2) := by
        have harg : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * τ =
            (((Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * τ) := by push_cast; ring
        rw [harg, norm_cexp_real_mul_I_mul]; congr 1; ring
      rw [h1, one_mul, h2]; ring_nf; exact le_rfl
    -- Split `ℤ` into `0`, `+(n+1)`, `-(n+1)`!
    let gZ : ℤ → ℝ := fun n => ‖jacobiTheta₂'_term n (α : ℂ) τ‖
    have hg0 : gZ 0 = 0 := by simp [gZ, jacobiTheta₂'_term]
    have hg_le : ∀ n : ℕ, gZ ((n + 1 : ℕ) : ℤ) ≤
        2 * Real.pi * Real.exp (-Real.pi / (2 * t)) *
          (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))) := by
      intro n
      dsimp only [gZ, jacobiTheta₂'_term, jacobiTheta₂_term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.exp_add, norm_mul]
      have h1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) * (α : ℂ))‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) * (α : ℂ) =
            (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) ^ 2 * τ)‖ =
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / t) := by
        have harg : (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) ^ 2 * τ =
            (((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * τ) := by push_cast; ring
        rw [harg, norm_cexp_real_mul_I_mul]
        simp only [τ, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
        congr 1; ring
      rw [h1, one_mul, h2, show |(((n + 1 : ℕ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) by
        push_cast; exact abs_of_nonneg (by positivity)]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hexp_le : -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / t ≤
          -Real.pi / (2 * t) + (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ)) := by
        have h1' : (1 : ℝ) / (2 * t) + ((n + 1 : ℕ) : ℝ) / 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / t := by
          rw [div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) ht]
          have : (2 * t) * ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by nlinarith
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left h1' Real.pi_pos.le
        have hL : Real.pi * (1 / (2 * t) + ((n + 1 : ℕ) : ℝ) / 2) =
            Real.pi / (2 * t) + Real.pi / 2 * ((n + 1 : ℕ) : ℝ) := by ring
        have hR : Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 / t) =
            Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / t := by ring
        have h1'' : -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / t = -(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / t) := by ring
        have h2'' : -Real.pi / (2 * t) + (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ)) =
            -(Real.pi / (2 * t) + Real.pi / 2 * ((n + 1 : ℕ) : ℝ)) := by ring
        linarith
      calc 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / t)
          ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) *
              Real.exp (-Real.pi / (2 * t) + (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))) := by
            gcongr
        _ = 2 * Real.pi * Real.exp (-Real.pi / (2 * t)) *
              (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))) := by
            rw [Real.exp_add]; ring
    have hg_neg_le : ∀ n : ℕ, gZ (-((n + 1 : ℕ) : ℤ)) ≤
        2 * Real.pi * Real.exp (-Real.pi / (2 * t)) *
          (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))) := by
      intro n
      have heq : gZ (-((n + 1 : ℕ) : ℤ)) = gZ ((n + 1 : ℕ) : ℤ) := by
        dsimp only [gZ, jacobiTheta₂'_term, jacobiTheta₂_term]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_intCast, Complex.norm_intCast, Int.cast_neg, abs_neg,
          Complex.exp_add, Complex.exp_add, norm_mul, norm_mul]
        have ha : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (α : ℂ))‖ = 1 := by
          have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (α : ℂ) =
              (((2 * Real.pi * (-((n + 1 : ℕ) : ℝ)) * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        have hb : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) * (α : ℂ))‖ = 1 := by
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) * (α : ℂ) =
              (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [ha, hb, one_mul, one_mul]
        congr 2; push_cast; ring
      rw [heq]; exact hg_le n
    have hnat : Summable (fun n : ℕ => gZ ((n + 1 : ℕ) : ℤ)) :=
      hsum_norm.comp_injective (fun a b h => by omega)
    have hneg_nat : Summable (fun n : ℕ => gZ (-((n + 1 : ℕ) : ℤ))) :=
      hsum_norm.comp_injective (fun a b h => by omega)
    have hsum_eq : ∑' k : ℤ, gZ k =
        (∑' n : ℕ, gZ ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, gZ (-((n + 1 : ℕ) : ℤ))) := by
      rw [tsum_int_split_zero (f := gZ) hsum_norm, hg0, zero_add]
    have hdom_sum := hgeom_sum.mul_left (2 * Real.pi * Real.exp (-Real.pi / (2 * t)))
    have h1 := Summable.tsum_le_tsum hg_le hnat hdom_sum
    have h2 := Summable.tsum_le_tsum hg_neg_le hneg_nat hdom_sum
    calc ‖∑' n : ℤ, jacobiTheta₂'_term n (α : ℂ) τ‖
        ≤ ∑' n : ℤ, gZ n := norm_tsum_le_tsum_norm hsum_norm
      _ = (∑' n : ℕ, gZ ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, gZ (-((n + 1 : ℕ) : ℤ))) := hsum_eq
      _ ≤ 2 * (∑' n : ℕ, (2 * Real.pi * Real.exp (-Real.pi / (2 * t))) *
            (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ)))) := by linarith
      _ = 2 * Real.pi * Real.exp (-Real.pi / (2 * t)) *
            (2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi / 2 * ((n + 1 : ℕ) : ℝ))) := by
            rw [tsum_mul_left]; ring
      _ ≤ 2 * Real.pi * C₁ * Real.exp (-Real.pi / (2 * t)) := by
            dsimp only [C₁]
            have hpos_fac : 0 ≤ 2 * Real.pi * Real.exp (-Real.pi / (2 * t)) := by positivity
            nlinarith
  -- Extract the bound on `|∑' m, (m - α) * exp(-π t (m - α)^2)|` from `hrhs` and `hnorm_lhs`.
  rw [hrhs, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * t ^ (3 / 2 : ℝ)), Real.norm_eq_abs] at hnorm_lhs
  have hpos_den : 0 < 2 * Real.pi * t ^ (3 / 2 : ℝ) := by positivity
  rw [show C₁ * t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi / (2 * t)) =
      (2 * Real.pi * C₁ * Real.exp (-Real.pi / (2 * t))) / (2 * Real.pi * t ^ (3 / 2 : ℝ)) by
        rw [Real.rpow_neg ht.le]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have htr : t ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        field_simp [hpi, htr]]
  rw [le_div_iff₀ hpos_den]
  linarith

/-- Uniform `O(u^(-1/2))` bound on `jacobiTheta₂ 0 (I * u)` for `0 < u ≤ 1`. -/
theorem jacobiTheta₂_zero_imag_bound :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * u) ≤ C_θ * u ^ (-(1 / 2 : ℝ)) := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ))) := by
    have hlt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-Real.pi))).congr fun n => ?_
    rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; ring
  let C_θ : ℝ := 1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ))
  have hC_pos : 0 < C_θ := by
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ)) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    dsimp only [C_θ]; linarith
  refine ⟨C_θ, hC_pos, fun u hu hu1 => ?_⟩
  have hfe := jacobiTheta₂_functional_equation 0 (Complex.I * (u : ℂ))
  have hnegIu : -Complex.I * (Complex.I * (u : ℂ)) = (u : ℂ) := by
    calc -Complex.I * (Complex.I * (u : ℂ)) = -(Complex.I * Complex.I) * (u : ℂ) := by ring
      _ = (u : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
  have hdiv : -1 / (Complex.I * (u : ℂ)) = Complex.I * ((1 / u : ℝ) : ℂ) := by
    push_cast
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp [Complex.I_ne_zero, huC]
    rw [Complex.I_sq]
  have hlhs : jacobiTheta₂ 0 (Complex.I * (u : ℂ)) =
      ((∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * u) : ℝ) : ℂ) := by
    unfold jacobiTheta₂ jacobiTheta₂_term
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast
    calc 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * 0 + (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * (u : ℂ))
        = (Real.pi : ℂ) * (Complex.I * Complex.I) * (k : ℂ) ^ 2 * (u : ℂ) := by ring
      _ = -(Real.pi : ℂ) * (k : ℂ) ^ 2 * (u : ℂ) := by rw [Complex.I_mul_I]; ring
  have hrhs_th : jacobiTheta₂ 0 (Complex.I * ((1 / u : ℝ) : ℂ)) =
      ((∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / u) : ℝ) : ℂ) := by
    unfold jacobiTheta₂ jacobiTheta₂_term
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast
    calc 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * 0 +
          (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * (Complex.I * (1 / (u : ℂ)))
        = (Real.pi : ℂ) * (Complex.I * Complex.I) * (k : ℂ) ^ 2 / (u : ℂ) := by ring
      _ = -(Real.pi : ℂ) * (k : ℂ) ^ 2 / (u : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hlhs, hnegIu, zero_div, hdiv, hrhs_th] at hfe
  simp only [pow_two, mul_zero, zero_div, Complex.exp_zero, mul_one] at hfe
  have hcpow : (u : ℂ) ^ (1 / 2 : ℂ) = ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hu.le]
  rw [hcpow] at hfe
  have hre_eq : ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * u) =
      u ^ (-(1 / 2 : ℝ)) * ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / u) := by
    have h1 := congrArg Complex.re hfe
    simp_rw [← pow_two] at h1
    have hcast : ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹ *
        ((∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / u) : ℝ) : ℂ) =
        ((u ^ (-(1 / 2 : ℝ)) * ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / u) : ℝ) : ℂ) := by
      rw [Real.rpow_neg hu.le]; push_cast; rfl
    rw [one_div, hcast, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  rw [hre_eq, mul_comm]
  gcongr
  -- Bound `∑' k : ℤ, Real.exp (-Real.pi * k^2 / u) ≤ C_θ`.
  have hsum_inv : Summable (fun k : ℤ => Real.exp (-Real.pi * (k : ℝ) ^ 2 / u)) := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (show 0 < 1 / u by positivity) 0
    refine h.congr fun k => ?_
    simp only [pow_zero, one_mul]; congr 1; ring
  let fR : ℤ → ℝ := fun k => Real.exp (-Real.pi * (k : ℝ) ^ 2 / u)
  have hnat : Summable (fun n : ℕ => fR ((n + 1 : ℕ) : ℤ)) :=
    hsum_inv.comp_injective (fun a b h => by omega)
  have hsplit : ∑' k : ℤ, fR k = 1 + 2 * ∑' n : ℕ, fR ((n + 1 : ℕ) : ℤ) := by
    have heven : ∀ n : ℕ, fR (-((n + 1 : ℕ) : ℤ)) = fR ((n + 1 : ℕ) : ℤ) := fun n => by
      dsimp only [fR]; push_cast; congr 1; ring
    have h0 : fR 0 = 1 := by simp [fR]
    rw [tsum_int_split_zero (f := fR) hsum_inv, h0, tsum_congr heven]; ring
  change ∑' k : ℤ, fR k ≤ C_θ
  rw [hsplit]
  dsimp only [C_θ]
  have hle : ∑' n : ℕ, fR ((n + 1 : ℕ) : ℤ) ≤ ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ)) := by
    refine Summable.tsum_le_tsum (fun n => ?_) hnat hgeom
    dsimp only [fR]
    apply Real.exp_le_exp.mpr
    rw [Int.cast_natCast]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1u : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / u := by
      rw [le_div_iff₀ hu]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1u Real.pi_pos.le
    have hR : Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 / u) = Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / u := by ring
    have hL' : -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / u = -(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / u) := by ring
    linarith
  linarith

/-- Uniform `O(u^(-3/2))` bound on `thetaE1 (x + I * u)` for all `x : ℝ` and `0 < u ≤ 1`. -/
theorem thetaE1_uniform_small_u_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (x u : ℝ), 0 < u → u ≤ 1 →
      ‖thetaE1 ((x : ℂ) + Complex.I * (u : ℂ))‖ ≤ C₀ * u ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C_θ, hC_θ_pos, hC_θ⟩ := jacobiTheta₂_zero_imag_bound
  let C₀ : ℝ := C_θ ^ 2
  refine ⟨C₀, by positivity, fun x u hu hu1 => ?_⟩
  have hτ : 0 < ((x : ℂ) + Complex.I * (u : ℂ)).im := by simp [hu]
  -- Bound `‖thetaB (x + I * u)‖ ≤ C_θ * u^(-1/2)`.
  have hB_le : ‖thetaB ((x : ℂ) + Complex.I * (u : ℂ))‖ ≤ C_θ * u ^ (-(1 / 2 : ℝ)) := by
    rw [thetaB_eq_tsum]
    have hsum_norm := summable_norm_thetaB_terms hτ
    have hsum_u : Summable (fun k : ℤ => Real.exp (-Real.pi * (k : ℝ) ^ 2 * u)) := by
      have h := summable_pow_mul_jacobiTheta₂_term_bound 0 hu 0
      exact h.congr fun k => by simp only [pow_zero, one_mul]; congr 1; ring
    have hterm_le : ∀ k : ℤ,
        ‖(-1 : ℂ) ^ k * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)))‖ ≤
        Real.exp (-Real.pi * (k : ℝ) ^ 2 * u) := by
      intro k
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      have harg : 8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)) =
          (((8 * Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (u : ℂ))) := by push_cast; ring
      rw [harg, norm_cexp_real_mul_I_mul]
      simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ Real.pi * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
      nlinarith
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      ((Summable.tsum_le_tsum hterm_le hsum_norm hsum_u).trans (hC_θ u hu hu1))
  -- Bound `‖thetaA (x + I * u)‖ ≤ (1 / √(Real.pi * u)) * (C_θ * u^(-1/2)) ≤ C_θ * u^(-1)`.
  have hA_le : ‖thetaA ((x : ℂ) + Complex.I * (u : ℂ))‖ ≤ C_θ * u⁻¹ := by
    rw [thetaA_eq_tsum hτ]
    have hsum_norm := summable_norm_thetaA_terms hτ
    have hsum_u : Summable (fun k : ℤ => Real.exp (-Real.pi * (k : ℝ) ^ 2 * u)) := by
      have h := summable_pow_mul_jacobiTheta₂_term_bound 0 hu 0
      exact h.congr fun k => by simp only [pow_zero, one_mul]; congr 1; ring
    have hsum_odd : Summable (fun m : ℤ => (Real.sqrt (Real.pi * u))⁻¹ * Real.exp (-Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * u)) :=
      (hsum_u.comp_injective (i := fun m : ℤ => 2 * m + 1) (fun a b h => by dsimp at h; omega)).mul_left _
    have hterm_le : ∀ m : ℤ,
        ‖(-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)))‖ ≤
        (Real.sqrt (Real.pi * u))⁻¹ * Real.exp (-Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * u) := by
      intro m
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_intCast]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)) =
          (((2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (u : ℂ))) := by
        push_cast; ring
      rw [harg, norm_cexp_real_mul_I_mul]
      simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      -- Use `y * exp(-y^2) ≤ 1` with `y = √(π u) * |2m+1|`.
      let y : ℝ := Real.sqrt (Real.pi * u) * |((2 * m + 1 : ℤ) : ℝ)|
      have hy_nn : 0 ≤ y := by positivity
      have hy_sq : y ^ 2 = Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * u := by
        dsimp only [y]
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
      have hy_exp : y * Real.exp (-(y ^ 2)) ≤ 1 := by
        have h1 : y ≤ Real.exp (y ^ 2) := by
          have h2 : 1 + y ^ 2 ≤ Real.exp (y ^ 2) := by linarith [Real.add_one_le_exp (y ^ 2)]
          nlinarith [sq_nonneg (y - 1)]
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).mpr h1
      have hsqrt_pos : 0 < Real.sqrt (Real.pi * u) := Real.sqrt_pos.mpr (by positivity)
      have hsplit_exp : Real.exp (-(2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2) * u) =
          Real.exp (-(y ^ 2)) * Real.exp (-Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * u) := by
        rw [← Real.exp_add, hy_sq]; congr 1; ring
      rw [hsplit_exp, ← mul_assoc]
      have hbound1 : |((2 * m + 1 : ℤ) : ℝ)| * Real.exp (-(y ^ 2)) ≤ (Real.sqrt (Real.pi * u))⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hsqrt_pos]
        calc |((2 * m + 1 : ℤ) : ℝ)| * Real.exp (-(y ^ 2)) * Real.sqrt (Real.pi * u)
            = y * Real.exp (-(y ^ 2)) := by dsimp only [y]; ring
          _ ≤ 1 := hy_exp
      exact mul_le_mul_of_nonneg_right hbound1 (Real.exp_pos _).le
    have hodd_le_all : ∑' m : ℤ, Real.exp (-Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * u) ≤
        ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * u) := by
      let gU : ℤ → ℝ := fun k => Real.exp (-Real.pi * (k : ℝ) ^ 2 * u)
      let e : ℤ ⊕ ℤ ≃ ℤ :=
        { toFun := Sum.elim (fun m => 2 * m) (fun m => 2 * m + 1)
          invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
          left_inv := fun s => by
            rcases s with m | m
            · simp
            · simp; omega
          right_inv := fun n => by
            dsimp only
            split_ifs
            · dsimp only [Sum.elim]; omega
            · dsimp only [Sum.elim]; omega }
      have hev : Summable (fun m : ℤ => gU (2 * m)) :=
        hsum_u.comp_injective (fun a b h => by omega)
      have hodd : Summable (fun m : ℤ => gU (2 * m + 1)) :=
        hsum_u.comp_injective (fun a b h => by omega)
      have hsplit : ∑' k : ℤ, gU k = (∑' m : ℤ, gU (2 * m)) + (∑' m : ℤ, gU (2 * m + 1)) := by
        have hcomp : gU ∘ e = Sum.elim (fun m => gU (2 * m)) (fun m => gU (2 * m + 1)) := by
          funext s; rcases s with m | m <;> rfl
        rw [← e.tsum_eq gU, show (fun s => gU (e s)) = gU ∘ e from rfl, hcomp]
        exact tsum_sum_elim hev hodd
      have hnn : 0 ≤ ∑' m : ℤ, gU (2 * m) := tsum_nonneg fun _ => (Real.exp_pos _).le
      change ∑' m : ℤ, gU (2 * m + 1) ≤ ∑' k : ℤ, gU k
      linarith
    have hsqrt_le : (Real.sqrt (Real.pi * u))⁻¹ ≤ u ^ (-(1 / 2 : ℝ)) := by
      have h1 : u ^ (1 / 2 : ℝ) ≤ Real.sqrt (Real.pi * u) := by
        rw [← Real.sqrt_eq_rpow]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.pi_gt_three]
      rw [Real.rpow_neg hu.le, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu _) h1
    calc ‖∑' m : ℤ, (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)))‖
        ≤ ∑' m : ℤ, ‖(-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m : ℤ, (Real.sqrt (Real.pi * u))⁻¹ * Real.exp (-Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * u) :=
          Summable.tsum_le_tsum hterm_le hsum_norm hsum_odd
      _ = (Real.sqrt (Real.pi * u))⁻¹ * ∑' m : ℤ, Real.exp (-Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 * u) :=
          tsum_mul_left
      _ ≤ u ^ (-(1 / 2 : ℝ)) * (C_θ * u ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hsqrt_le (hodd_le_all.trans (hC_θ u hu hu1))
            (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
      _ = C_θ * (u ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) := by ring
      _ = C_θ * u⁻¹ := by
          rw [← Real.rpow_add hu, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  unfold thetaE1
  rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have h12_le : (1 / 2 : ℝ) * (C_θ * u⁻¹) * (C_θ * u ^ (-(1 / 2 : ℝ))) ≤ C₀ * u ^ (-(3 / 2 : ℝ)) := by
    have hrpow : u⁻¹ * u ^ (-(1 / 2 : ℝ)) = u ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]; norm_num
    dsimp only [C₀]
    calc (1 / 2 : ℝ) * (C_θ * u⁻¹) * (C_θ * u ^ (-(1 / 2 : ℝ)))
        = (1 / 2 : ℝ) * (C_θ ^ 2 * (u⁻¹ * u ^ (-(1 / 2 : ℝ)))) := by ring
      _ = (1 / 2 : ℝ) * (C_θ ^ 2 * u ^ (-(3 / 2 : ℝ))) := by rw [hrpow]
      _ ≤ C_θ ^ 2 * u ^ (-(3 / 2 : ℝ)) := by
          have : 0 ≤ C_θ ^ 2 * u ^ (-(3 / 2 : ℝ)) := by positivity
          linarith
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hB_le (norm_nonneg _) (by positivity)).trans h12_le

/-- Uniform exponential decay `O(exp(-2 π u))` for `thetaE1 (x + I * u)` when `u ≥ 1`. -/
theorem thetaE1_large_u_bound :
    ∃ C_inf : ℝ, 0 < C_inf ∧ ∀ (x u : ℝ), 1 ≤ u →
      ‖thetaE1 ((x : ℂ) + Complex.I * (u : ℂ))‖ ≤ C_inf * Real.exp (-2 * Real.pi * u) := by
  have hsumB1 : Summable (fun k : ℤ => Real.exp (-8 * Real.pi * (k : ℝ) ^ 2)) := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (by norm_num : (0 : ℝ) < 8) 0
    exact h.congr fun k => by simp only [pow_zero, one_mul]; congr 1; ring
  have hsumA1 : Summable (fun m : ℤ => |((2 * m + 1 : ℤ) : ℝ)| *
      Real.exp (-2 * Real.pi * (((2 * m + 1 : ℤ) : ℝ) ^ 2 - 1))) := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (by norm_num : (0 : ℝ) < 2) 1
    have h1 : Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (-2 * Real.pi * (n : ℝ) ^ 2)) :=
      h.congr fun n => by
        simp only [pow_one, mul_zero]; congr 1
        · exact Int.cast_abs
        · congr 1; ring
    have hinj : Function.Injective (fun m : ℤ => 2 * m + 1) := fun a b h => by dsimp at h; omega
    refine ((h1.comp_injective hinj).mul_left (Real.exp (2 * Real.pi))).congr fun m => ?_
    dsimp only [Function.comp_apply]
    rw [show Real.exp (2 * Real.pi) * (|((2 * m + 1 : ℤ) : ℝ)| * Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2)) =
        |((2 * m + 1 : ℤ) : ℝ)| * (Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2)) by ring,
      ← Real.exp_add]
    congr 2; ring
  let CB : ℝ := ∑' k : ℤ, Real.exp (-8 * Real.pi * (k : ℝ) ^ 2)
  let CA : ℝ := ∑' m : ℤ, |((2 * m + 1 : ℤ) : ℝ)| * Real.exp (-2 * Real.pi * (((2 * m + 1 : ℤ) : ℝ) ^ 2 - 1))
  have hCB_nn : 0 ≤ CB := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hCA_nn : 0 ≤ CA := tsum_nonneg fun _ => by positivity
  refine ⟨CA * CB + 1, by nlinarith, fun x u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hτ : 0 < ((x : ℂ) + Complex.I * (u : ℂ)).im := by simp [hu0]
  have hB_le : ‖thetaB ((x : ℂ) + Complex.I * (u : ℂ))‖ ≤ CB := by
    rw [thetaB_eq_tsum]
    have hsn := summable_norm_thetaB_terms hτ
    refine (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum (fun k => ?_) hsn hsumB1)
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have harg : 8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)) =
        (((8 * Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (u : ℂ))) := by push_cast; ring
    rw [harg, norm_cexp_real_mul_I_mul]
    simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ Real.pi * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
    nlinarith
  have hA_le : ‖thetaA ((x : ℂ) + Complex.I * (u : ℂ))‖ ≤ CA * Real.exp (-2 * Real.pi * u) := by
    rw [thetaA_eq_tsum hτ]
    have hsn := summable_norm_thetaA_terms hτ
    have hdom := hsumA1.mul_right (Real.exp (-2 * Real.pi * u))
    have hle : ∀ m : ℤ,
        ‖(-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)))‖ ≤
        (|((2 * m + 1 : ℤ) : ℝ)| * Real.exp (-2 * Real.pi * (((2 * m + 1 : ℤ) : ℝ) ^ 2 - 1))) *
          Real.exp (-2 * Real.pi * u) := by
      intro m
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_intCast]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)) =
          (((2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (u : ℂ))) := by
        push_cast; ring
      rw [harg, norm_cexp_real_mul_I_mul]
      simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      rw [mul_assoc (|((2 * m + 1 : ℤ) : ℝ)|), ← Real.exp_add]
      gcongr
      have hsq1 : (1 : ℝ) ≤ ((2 * m + 1 : ℤ) : ℝ) ^ 2 := by
        have hne : (2 * m + 1 : ℤ) ≠ 0 := by omega
        have h1 : (1 : ℤ) ≤ (2 * m + 1) ^ 2 := by
          have : 0 < (2 * m + 1) ^ 2 := sq_pos_of_ne_zero hne; omega
        exact_mod_cast h1
      have hdiff : 0 ≤ (((2 * m + 1 : ℤ) : ℝ) ^ 2 - 1) * (u - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hmul := mul_nonneg Real.pi_pos.le hdiff
      linarith
    calc ‖∑' m : ℤ, (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((x : ℂ) + Complex.I * (u : ℂ)))‖
        ≤ ∑' m : ℤ, _ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' m : ℤ, _ := Summable.tsum_le_tsum hle hsn hdom
      _ = CA * Real.exp (-2 * Real.pi * u) := tsum_mul_right
  unfold thetaE1
  rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have hprod : (1 / 2 : ℝ) * (CA * Real.exp (-2 * Real.pi * u)) * CB ≤
      (CA * CB + 1) * Real.exp (-2 * Real.pi * u) := by
    have h1 : (1 / 2 : ℝ) * (CA * CB) ≤ CA * CB + 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * Real.pi * u)).le
    linarith
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hB_le (norm_nonneg _) (by positivity)).trans hprod

/-- At every rational cusp `r : ℚ`, `thetaE1 (r + I * u)` is uniformly bounded for `u ∈ (0, 1]`. -/
theorem thetaE1_cusp_bounded (r : ℚ) :
    ∃ M_r : ℝ, 0 < M_r ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      ‖thetaE1 ((r : ℂ) + Complex.I * (u : ℂ))‖ ≤ M_r := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := poisson_deriv_gaussian_bound
  obtain ⟨C_θ, hC_θ_pos, hC_θ⟩ := jacobiTheta₂_zero_imag_bound
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := thetaE1_uniform_small_u_bound
  let b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  let u₀ : ℝ := 1 / (32 * (b : ℝ) ^ 2)
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_le : u₀ ≤ 1 := by
    dsimp only [u₀]
    rw [div_le_one (by positivity)]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    nlinarith
  -- For `0 < u ≤ u₀`, split `thetaA (r + I * u)` into `2 * b` residue classes mod `2 * b`.
  let c_r : ℝ := Real.pi / (64 * (b : ℝ) ^ 2)
  have hc_r_pos : 0 < c_r := by positivity
  let M_small : ℝ := (2 * (b : ℝ)) * (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) *
    C_θ * (2 / c_r ^ 2)
  let M_mid : ℝ := C₀ * u₀ ^ (-(3 / 2 : ℝ))
  refine ⟨max M_small M_mid + 1, by positivity, fun u hu hu1 => ?_⟩
  by_cases hle : u ≤ u₀
  · have hτ : 0 < ((r : ℂ) + Complex.I * (u : ℂ)).im := by simp [hu]
    -- Bound `‖thetaB (r + I * u)‖ ≤ C_θ * u^(-1/2)`.
    have hB_le : ‖thetaB ((r : ℂ) + Complex.I * (u : ℂ))‖ ≤ C_θ * u ^ (-(1 / 2 : ℝ)) := by
      rw [thetaB_eq_tsum]
      have hsn := summable_norm_thetaB_terms hτ
      have hsum_u : Summable (fun k : ℤ => Real.exp (-Real.pi * (k : ℝ) ^ 2 * u)) := by
        have h := summable_pow_mul_jacobiTheta₂_term_bound 0 hu 0
        exact h.congr fun k => by simp only [pow_zero, one_mul]; congr 1; ring
      have hterm_le : ∀ k : ℤ,
          ‖(-1 : ℂ) ^ k * Complex.exp (8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * ((r : ℂ) + Complex.I * (u : ℂ)))‖ ≤
          Real.exp (-Real.pi * (k : ℝ) ^ 2 * u) := by
        intro k
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
        have harg : 8 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * ((r : ℂ) + Complex.I * (u : ℂ)) =
            (((8 * Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I * ((r : ℂ) + Complex.I * (u : ℂ))) := by push_cast; ring
        rw [harg, norm_cexp_real_mul_I_mul]
        simp only [add_im, ratCast_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ Real.pi * (k : ℝ) ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
        nlinarith
      exact (norm_tsum_le_tsum_norm hsn).trans
        ((Summable.tsum_le_tsum hterm_le hsn hsum_u).trans (hC_θ u hu hu1))
    -- Bound `‖thetaA (r + I * u)‖` by splitting `m = (2 * b) * q + j`.
    have hA_le : ‖thetaA ((r : ℂ) + Complex.I * (u : ℂ))‖ ≤
        (2 * (b : ℝ)) * (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-c_r / u) := by
      rw [thetaA_eq_tsum hτ]
      let fA : ℤ → ℂ := fun m =>
        (-1 : ℂ) ^ m * ((2 * m + 1 : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((r : ℂ) + Complex.I * (u : ℂ)))
      have hfA : Summable fA := (summable_norm_thetaA_terms hτ).of_norm
      let e : Fin (2 * b) × ℤ ≃ ℤ := modEquivInt (2 * b) (by omega)
      have hprod_sum : Summable (fA ∘ e) := e.summable_iff.mpr hfA
      have hsplit : ∑' m : ℤ, fA m = ∑ j : Fin (2 * b), ∑' q : ℤ, fA (e (j, q)) := by
        rw [← e.tsum_eq fA, show (fun p => fA (e p)) = fA ∘ e from rfl, hprod_sum.tsum_prod, tsum_fintype]
        rfl
      change ‖∑' m : ℤ, fA m‖ ≤ _
      rw [hsplit]
      have hclass : ∀ j : Fin (2 * b),
          ‖∑' q : ℤ, fA (e (j, q))‖ ≤
            (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-c_r / u) := by
        intro j
        let α : ℝ := -(((2 * j.1 + 1 : ℕ) : ℝ) / (4 * (b : ℝ)))
        let t : ℝ := 32 * (b : ℝ) ^ 2 * u
        have ht_pos : 0 < t := by positivity
        have ht_le1 : t ≤ 1 := by
          dsimp only [t, u₀] at hle ⊢
          rwa [le_div_iff₀ (by positivity), mul_comm] at hle
        -- Factor out the `q`-independent unit-modulus phase `phase_j`!
        let phase_j : ℂ := (-1 : ℂ) ^ j.1 *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * j.1 + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ))
        have hphase_norm : ‖phase_j‖ = 1 := by
          dsimp only [phase_j]
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2 * j.1 + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) =
              (((2 * Real.pi * ((2 * j.1 + 1 : ℕ) : ℝ) ^ 2 * (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        have hterm_eq : ∀ q : ℤ, fA (e (j, q)) =
            phase_j * (((4 * (b : ℝ)) : ℂ) *
              ((((q : ℝ) - α) * Real.exp (-Real.pi * t * ((q : ℝ) - α) ^ 2) : ℝ) : ℂ)) := by
          intro q
          dsimp only [fA, e, modEquivInt, Equiv.coe_fn_mk, phase_j]
          have h2b : ((2 * b : ℕ) : ℤ) = 2 * (b : ℤ) := by push_cast; rfl
          rw [h2b]
          have hsign : (-1 : ℂ) ^ (2 * (b : ℤ) * q + (j.1 : ℤ)) = (-1 : ℂ) ^ j.1 := by
            rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast,
              show 2 * (b : ℤ) * q = 2 * ((b : ℤ) * q) by ring, zpow_mul,
              show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
          have hlin : ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) =
              ((4 * (b : ℝ) : ℝ) : ℂ) * (((q : ℝ) - α : ℝ) : ℂ) := by
            dsimp only [α]
            push_cast
            have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
            field_simp [hbC]; ring
          have hexp_re : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * (r : ℂ)) =
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 * j.1 + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ)) := by
            have hdiff_int : ∃ k : ℤ,
                ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * (r : ℂ) -
                ((2 * j.1 + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) = (k : ℂ) := by
              refine ⟨(16 * (b : ℤ) * q ^ 2 + 8 * (2 * (j.1 : ℤ) + 1) * q) * r.num, ?_⟩
              have hbC : ((b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
              have hr_eq : (r : ℂ) = (r.num : ℂ) / ((b : ℕ) : ℂ) := by
                dsimp only [b]; exact_mod_cast (Rat.num_div_den r).symm
              rw [hr_eq]
              push_cast; field_simp [hbC]; ring
            obtain ⟨k, hk⟩ := hdiff_int
            have hadd : 2 * (Real.pi : ℂ) * Complex.I *
                ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * (r : ℂ) =
                2 * (Real.pi : ℂ) * Complex.I * ((2 * j.1 + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) +
                (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
              linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hk
            rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          have hexp_im : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * (Complex.I * (u : ℂ))) =
              Complex.exp ((-Real.pi * t * ((q : ℝ) - α) ^ 2 : ℝ) : ℂ) := by
            congr 1
            have hlinR : ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℝ) = 4 * (b : ℝ) * ((q : ℝ) - α) := by
              dsimp only [α]; push_cast; field_simp [hbR.ne']; ring
            have hsqR : 2 * Real.pi * ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℝ) ^ 2 * u =
                Real.pi * t * ((q : ℝ) - α) ^ 2 := by
              rw [hlinR]; dsimp only [t]; ring
            have hsqC : 2 * (Real.pi : ℂ) * ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * (u : ℂ) =
                (Real.pi : ℂ) * (t : ℂ) * (((q : ℝ) - α : ℝ) : ℂ) ^ 2 := by
              exact_mod_cast hsqR
            calc 2 * (Real.pi : ℂ) * Complex.I *
                  ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * (Complex.I * (u : ℂ))
                = (Complex.I * Complex.I) *
                    (2 * (Real.pi : ℂ) * ((2 * (2 * (b : ℤ) * q + (j.1 : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * (u : ℂ)) := by ring
              _ = -((Real.pi : ℂ) * (t : ℂ) * (((q : ℝ) - α : ℝ) : ℂ) ^ 2) := by
                    rw [Complex.I_mul_I, hsqC]; ring
              _ = ((-Real.pi * t * ((q : ℝ) - α) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hsign, mul_add (2 * (Real.pi : ℂ) * Complex.I * _), Complex.exp_add, hexp_re, hexp_im, hlin]
          push_cast; ring
        rw [tsum_congr hterm_eq, tsum_mul_left, tsum_mul_left, ← Complex.ofReal_tsum,
          norm_mul phase_j, hphase_norm, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg b), Real.norm_eq_abs]
        have hbd := hC₁ α t ht_pos ht_le1
        have hcr_eq : -Real.pi / (2 * t) = -c_r / u := by
          dsimp only [t, c_r]; field_simp [hbR.ne', hu.ne']; ring
        rw [hcr_eq] at hbd
        calc (4 * (b : ℝ)) * |∑' q : ℤ, ((q : ℝ) - α) * Real.exp (-Real.pi * t * ((q : ℝ) - α) ^ 2)|
            ≤ (4 * (b : ℝ)) * (C₁ * t ^ (-(3 / 2 : ℝ)) * Real.exp (-c_r / u)) := by gcongr
          _ = (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-c_r / u) := by
              dsimp only [t]; ring
      calc ‖∑ j : Fin (2 * b), ∑' q : ℤ, fA (e (j, q))‖
          ≤ ∑ j : Fin (2 * b), ‖∑' q : ℤ, fA (e (j, q))‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (2 * b),
              (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-c_r / u) :=
            Finset.sum_le_sum fun j _ => hclass j
        _ = (2 * (b : ℝ)) * (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-c_r / u) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    -- Combine `hA_le`, `hB_le`, and `u^(-2) * exp(-c_r / u) ≤ 2 / c_r^2`!
    have hu2_exp : u ^ (-(2 : ℝ)) * Real.exp (-c_r / u) ≤ 2 / c_r ^ 2 := by
      let x : ℝ := c_r / u
      have hx : 0 < x := by positivity
      have hexp_ge : x ^ 2 / 2 ≤ Real.exp x := by
        have h := Real.sum_le_exp_of_nonneg hx.le 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
        linarith
      have h1 : x ^ 2 * Real.exp (-x) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
        linarith
      have hu2 : u ^ (-(2 : ℝ)) = (u ^ 2)⁻¹ := by
        rw [Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hu2, show -c_r / u = -x by dsimp only [x]; ring]
      calc (u ^ 2)⁻¹ * Real.exp (-x)
          = (x ^ 2 * Real.exp (-x)) / c_r ^ 2 := by
            dsimp only [x]; field_simp [hc_r_pos.ne', hu.ne']
        _ ≤ 2 / c_r ^ 2 := by gcongr
    have hmul_rpow : (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) =
        (32 * (b : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ (-(2 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hu.le, mul_assoc, ← Real.rpow_add hu]
      norm_num
    unfold thetaE1
    rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) * ‖thetaA ((r : ℂ) + Complex.I * (u : ℂ))‖ * ‖thetaB ((r : ℂ) + Complex.I * (u : ℂ))‖
        ≤ 1 * ((2 * (b : ℝ)) * (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-c_r / u)) *
            (C_θ * u ^ (-(1 / 2 : ℝ))) := by
          have h1 : (1 / 2 : ℝ) * ‖thetaA ((r : ℂ) + Complex.I * (u : ℂ))‖ ≤
              1 * ((2 * (b : ℝ)) * (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-c_r / u)) := by
            nlinarith [norm_nonneg (thetaA ((r : ℂ) + Complex.I * (u : ℂ)))]
          exact mul_le_mul h1 hB_le (norm_nonneg _) (by positivity)
      _ = (2 * (b : ℝ)) * (4 * (b : ℝ)) * C₁ * C_θ *
            ((32 * (b : ℝ) ^ 2 * u) ^ (-(3 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) * Real.exp (-c_r / u) := by ring
      _ = (2 * (b : ℝ)) * (4 * (b : ℝ)) * C₁ * (32 * (b : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) * C_θ *
            (u ^ (-(2 : ℝ)) * Real.exp (-c_r / u)) := by rw [hmul_rpow]; ring
      _ ≤ M_small := by dsimp only [M_small]; gcongr
      _ ≤ max M_small M_mid + 1 := by linarith [le_max_left M_small M_mid]
  · push Not at hle
    have h1 := hC₀ (r : ℝ) u hu hu1
    have hrpow_le : u ^ (-(3 / 2 : ℝ)) ≤ u₀ ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hu.le, Real.rpow_neg hu₀_pos.le, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu₀_pos _)
        (Real.rpow_le_rpow hu₀_pos.le hle.le (by norm_num))
    calc ‖thetaE1 ((r : ℂ) + Complex.I * (u : ℂ))‖
        = ‖thetaE1 (((r : ℝ) : ℂ) + Complex.I * (u : ℂ))‖ := by norm_cast
      _ ≤ C₀ * u ^ (-(3 / 2 : ℝ)) := h1
      _ ≤ M_mid := by dsimp only [M_mid]; gcongr
      _ ≤ max M_small M_mid + 1 := by linarith [le_max_right M_small M_mid]

/-- Continuity of `u ↦ thetaE1 (x + I * u)` on `Set.Ioi 0`. -/
theorem continuousOn_thetaE1_vertical (x : ℝ) :
    ContinuousOn (fun u : ℝ => thetaE1 ((x : ℂ) + Complex.I * (u : ℂ))) (Set.Ioi 0) := by
  intro u hu
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  have hcont_arg : Continuous (fun t : ℝ => (x : ℂ) + Complex.I * (t : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hA : ContinuousAt (fun t : ℝ => thetaA ((x : ℂ) + Complex.I * (t : ℂ))) u := by
    unfold thetaA
    have h2 : 0 < (2 * ((x : ℂ) + Complex.I * (u : ℂ))).im := by simp [hu0]
    have hcont2 := (continuousAt_jacobiTheta₂' (1 / 4) h2).comp
      (f := fun t : ℝ => ((1 / 4 : ℂ), 2 * ((x : ℂ) + Complex.I * (t : ℂ))))
      (Continuous.continuousAt (continuous_const.prodMk (continuous_const.mul hcont_arg)))
    exact continuousAt_const.mul hcont2
  have hB : ContinuousAt (fun t : ℝ => thetaB ((x : ℂ) + Complex.I * (t : ℂ))) u := by
    unfold thetaB
    have h8 : 0 < (8 * ((x : ℂ) + Complex.I * (u : ℂ))).im := by simp [hu0]
    exact (continuousAt_jacobiTheta₂ (1 / 2) h8).comp
      (f := fun t : ℝ => ((1 / 2 : ℂ), 8 * ((x : ℂ) + Complex.I * (t : ℂ))))
      (Continuous.continuousAt (continuous_const.prodMk (continuous_const.mul hcont_arg)))
  exact ((continuousAt_const.mul hA).mul hB).continuousWithinAt

/-- **Integrability on `(0, ∞)`** at every rational cusp `r : ℚ`. -/
theorem integrableOn_thetaE1_Ioi (r : ℚ) :
    IntegrableOn (fun u : ℝ => thetaE1 ((r : ℂ) + Complex.I * (u : ℂ))) (Set.Ioi (0 : ℝ)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      by_cases h1 : u ≤ 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (by linarith)
    · rintro (⟨h, _⟩ | h) <;> linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨M_r, _, hM⟩ := thetaE1_cusp_bounded r
    have hmeas : AEStronglyMeasurable (fun u : ℝ => thetaE1 ((r : ℂ) + Complex.I * (u : ℂ)))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      have hcont := (continuousOn_thetaE1_vertical (r : ℝ)).mono
        (fun u hu => Set.mem_Ioi.mpr hu.1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0)
      have hcast : (fun u : ℝ => thetaE1 ((r : ℂ) + Complex.I * (u : ℂ))) =
          (fun u : ℝ => thetaE1 (((r : ℝ) : ℂ) + Complex.I * (u : ℂ))) := by
        funext u; norm_cast
      rw [hcast]
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_r)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hM u hu.1 hu.2
  · obtain ⟨C_inf, _, hC⟩ := thetaE1_large_u_bound
    have hmeas : AEStronglyMeasurable (fun u : ℝ => thetaE1 ((r : ℂ) + Complex.I * (u : ℂ)))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hcont := (continuousOn_thetaE1_vertical (r : ℝ)).mono
        (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
      have hcast : (fun u : ℝ => thetaE1 ((r : ℂ) + Complex.I * (u : ℂ))) =
          (fun u : ℝ => thetaE1 (((r : ℝ) : ℂ) + Complex.I * (u : ℂ))) := by
        funext u; norm_cast
      rw [hcast]
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hdom : IntegrableOn (fun u : ℝ => C_inf * Real.exp (-2 * Real.pi * u)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -2 * Real.pi < 0) 1).const_mul C_inf
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1 := hC (r : ℝ) u (Set.mem_Ioi.mp hu).le
    simpa only [Complex.ofReal_ratCast] using h1

/-! ### Part 4: Period function `G`, cusp limits `M`, modular relations, and final assembly -/

/-- Crude polynomial bound `|E1.LFunction N| ≤ 9 * N^3` for all `N ≥ 1`. -/
theorem LFunction_E1_norm_le (N : ℕ) (hN : 1 ≤ N) :
    ‖(E1.LFunction N : ℂ)‖ ≤ 9 * (N : ℝ) ^ 3 := by
  rw [LFunction_E1_eq_cTheta N hN, Complex.norm_intCast]
  have hcard : (primaryNormSet N).card ≤ (2 * N + 1) ^ 2 := by
    have hsub : primaryNormSet N ⊆
        (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).image (fun p => (⟨p.1, p.2⟩ : GaussianInt)) :=
      Finset.filter_subset _ _
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))
      (s := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N)
    rw [Finset.card_product, Int.card_Icc] at h2
    have hIcc : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hIcc, ← pow_two] at h2
    exact h1.trans h2
  have hsum_le : |cTheta N| ≤ (primaryNormSet N).card * (N : ℤ) := by
    unfold cTheta
    calc |∑ α ∈ primaryNormSet N, α.re|
        ≤ ∑ α ∈ primaryNormSet N, |α.re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α ∈ primaryNormSet N, (N : ℤ) := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [mem_primaryNormSet] at hα
          have hsq : α.re ^ 2 + α.im ^ 2 = (N : ℤ) := by
            rw [← hα.2]; change _ = α.re * α.re - (-1) * α.im * α.im; ring
          rw [abs_le]; constructor <;> nlinarith
      _ = (primaryNormSet N).card * (N : ℤ) := by simp
  have hZ : |cTheta N| ≤ (2 * (N : ℤ) + 1) ^ 2 * (N : ℤ) :=
    hsum_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by omega))
  have hR : (|cTheta N| : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2 * (N : ℝ) := by exact_mod_cast hZ
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h21 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
  have hsq : (2 * (N : ℝ) + 1) ^ 2 ≤ (3 * (N : ℝ)) ^ 2 := by nlinarith
  have hmul : (2 * (N : ℝ) + 1) ^ 2 * (N : ℝ) ≤ (3 * (N : ℝ)) ^ 2 * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hsq (by positivity)
  linarith

/-- Every nonzero Fourier coefficient `E1.LFunction N` has `N % 4 = 1`. -/
theorem LFunction_E1_mod_four_eq_one {N : ℕ} (hN : 1 ≤ N) (hne : E1.LFunction N ≠ 0) :
    N % 4 = 1 := by
  rw [LFunction_E1_eq_cTheta N hN] at hne
  have hne_set : (primaryNormSet N).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (by simp [cTheta, hemp])
  obtain ⟨α, hα⟩ := hne_set
  rw [mem_primaryNormSet] at hα
  have hsq : α.re ^ 2 + α.im ^ 2 = (N : ℤ) := by
    rw [← hα.2]; change _ = α.re * α.re - (-1) * α.im * α.im; ring
  have hre4 : (α.re ^ 2) % 4 = 1 := by
    have h1 : α.re = 2 * (α.re / 2) + 1 := by have := hα.1.1; omega
    rw [h1]
    have : (2 * (α.re / 2) + 1) ^ 2 = 4 * ((α.re / 2) ^ 2 + α.re / 2) + 1 := by ring
    omega
  have him4 : (α.im ^ 2) % 4 = 0 := by
    have h1 : α.im = 2 * (α.im / 2) := by have := hα.1.2.1; omega
    rw [h1]
    have : (2 * (α.im / 2)) ^ 2 = 4 * (α.im / 2) ^ 2 := by ring
    omega
  omega

/-- Auxiliary summability of `9 * (j + 1)^3 * exp(-c * (j + 1))` for `c > 0`. -/
private lemma summable_poly_exp_nat {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => 9 * ((j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-c * ((j + 1 : ℕ) : ℝ))) := by
  have hlt : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 hlt
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hlt
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hlt
  have h0 := summable_geometric_of_norm_lt_one hlt
  have hcomb : Summable (fun j : ℕ =>
      (9 * Real.exp (-c)) * (((j : ℝ) ^ 3 * Real.exp (-c) ^ j) +
        3 * ((j : ℝ) ^ 2 * Real.exp (-c) ^ j) +
        3 * ((j : ℝ) ^ 1 * Real.exp (-c) ^ j) +
        (Real.exp (-c) ^ j))) :=
    (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).mul_left (9 * Real.exp (-c))
  refine hcomb.congr fun j => ?_
  have hexp : Real.exp (-c * ((j + 1 : ℕ) : ℝ)) = Real.exp (-c) * Real.exp (-c) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]; push_cast; ring

/-- The period antiderivative `periodG z = ∑' j : ℕ, (a(j+1)/(j+1)) * exp(2πi (j+1) z)`. -/
noncomputable def periodG (z : ℂ) : ℂ :=
  ∑' j : ℕ, (E1.LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * z)

/-- Summability of the `periodG` series for `0 < z.im`. -/
theorem summable_periodG_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Summable (fun j : ℕ =>
      (E1.LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * z)) := by
  have hdom := summable_poly_exp_nat (show 0 < 2 * Real.pi * z.im by positivity)
  refine Summable.of_norm_bounded hdom fun j => ?_
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * z =
      (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I * z) := by push_cast; ring
  rw [harg, norm_cexp_real_mul_I_mul]
  have h1 : ‖(E1.LFunction (j + 1) : ℂ)‖ / ((j + 1 : ℕ) : ℝ) ≤ 9 * ((j + 1 : ℕ) : ℝ) ^ 3 := by
    have hge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    exact (div_le_self (norm_nonneg _) hge1).trans (LFunction_E1_norm_le (j + 1) (by omega))
  have hexp_eq : -(2 * Real.pi * ((j + 1 : ℕ) : ℝ)) * z.im = -(2 * Real.pi * z.im) * ((j + 1 : ℕ) : ℝ) := by ring
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Holomorphic derivative `HasDerivAt periodG (2πi * thetaE1 z) z` on `{z | 0 < z.im}`. -/
theorem hasDerivAt_periodG {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt periodG (2 * (Real.pi : ℂ) * Complex.I * thetaE1 z) z := by
  let r₀ : ℝ := z.im / 2
  have hr₀ : 0 < r₀ := by positivity
  let U : Set ℂ := Metric.ball z r₀
  let g : ℕ → ℂ → ℂ := fun j w =>
    (E1.LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * w)
  let g' : ℕ → ℂ → ℂ := fun j w =>
    2 * (Real.pi : ℂ) * Complex.I * (E1.LFunction (j + 1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * w)
  let u : ℕ → ℝ := fun j =>
    (2 * Real.pi) * (9 * ((j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(2 * Real.pi * r₀) * ((j + 1 : ℕ) : ℝ)))
  have hu : Summable u := (summable_poly_exp_nat (show 0 < 2 * Real.pi * r₀ by positivity)).mul_left _
  have hderiv_term : ∀ j w, w ∈ U → HasDerivAt (g j) (g' j w) w := by
    intro j w _
    dsimp only [g, g']
    have hmul : HasDerivAt (fun x : ℂ => 2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * x)
        (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ)) w := by
      simpa using (hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ))
    have hexp := hmul.cexp
    have hsc := hexp.const_mul ((E1.LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ))
    have hder_eq : (E1.LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * w) *
          (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ))) =
        2 * (Real.pi : ℂ) * Complex.I * (E1.LFunction (j + 1) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * w) := by
      have hjne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hjne]
    rw [← hder_eq]
    exact hsc
  have hbound : ∀ j w, w ∈ U → ‖g' j w‖ ≤ u j := by
    intro j w hw
    have hw_im : r₀ ≤ w.im := by
      have hdist : ‖w - z‖ < r₀ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hw
      have him : |w.im - z.im| ≤ ‖w - z‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
      have h1 := (abs_le.mp (him.trans hdist.le)).1
      dsimp only [r₀] at h1 ⊢; linarith
    dsimp only [g', u]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * w =
        (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I * w) := by push_cast; ring
    rw [harg, norm_cexp_real_mul_I_mul]
    have hL := LFunction_E1_norm_le (j + 1) (by omega)
    have hexp_le : Real.exp (-(2 * Real.pi * ((j + 1 : ℕ) : ℝ)) * w.im) ≤
        Real.exp (-(2 * Real.pi * r₀) * ((j + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ 2 * Real.pi * ((j + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    calc 2 * Real.pi * ‖(E1.LFunction (j + 1) : ℂ)‖ * Real.exp (-(2 * Real.pi * ((j + 1 : ℕ) : ℝ)) * w.im)
        ≤ 2 * Real.pi * (9 * ((j + 1 : ℕ) : ℝ) ^ 3) * Real.exp (-(2 * Real.pi * r₀) * ((j + 1 : ℕ) : ℝ)) := by
          gcongr
      _ = 2 * Real.pi * (9 * ((j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(2 * Real.pi * r₀) * ((j + 1 : ℕ) : ℝ))) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball z r₀).isPreconnected
    hderiv_term hbound (Metric.mem_ball_self hr₀) (summable_periodG_of_im_pos hz) (Metric.mem_ball_self hr₀)
  have hsum_eq : (∑' j : ℕ, g' j z) = 2 * (Real.pi : ℂ) * Complex.I * thetaE1 z := by
    rw [thetaE1_eq_tsum hz, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [g']; ring
  rw [← hsum_eq]
  exact htsum

/-- `periodG (x + I * u) → 0` as `u → ∞`. -/
theorem tendsto_periodG_imag_atTop (x : ℝ) :
    Tendsto (fun u : ℝ => periodG ((x : ℂ) + Complex.I * (u : ℂ))) atTop (𝓝 0) := by
  let S : ℝ := ∑' j : ℕ, 9 * ((j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * Real.pi * (j : ℝ))
  have hsumS : Summable (fun j : ℕ => 9 * ((j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * Real.pi * (j : ℝ))) := by
    have h := (summable_poly_exp_nat (show 0 < 2 * Real.pi by positivity)).mul_left (Real.exp (2 * Real.pi))
    refine h.congr fun j => ?_
    rw [show Real.exp (2 * Real.pi) * (9 * ((j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(2 * Real.pi) * ((j + 1 : ℕ) : ℝ))) =
        9 * ((j + 1 : ℕ) : ℝ) ^ 3 * (Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi) * ((j + 1 : ℕ) : ℝ))) by ring,
      ← Real.exp_add]
    congr 2; push_cast; ring
  have hbound : ∀ u : ℝ, 1 ≤ u → ‖periodG ((x : ℂ) + Complex.I * (u : ℂ))‖ ≤ S * Real.exp (-2 * Real.pi * u) := by
    intro u hu
    have hu0 : 0 < u := by linarith
    have hτ : 0 < ((x : ℂ) + Complex.I * (u : ℂ)).im := by simp [hu0]
    unfold periodG
    have hdom := hsumS.mul_right (Real.exp (-2 * Real.pi * u))
    have hle : ∀ j : ℕ,
        ‖(E1.LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * ((x : ℂ) + Complex.I * (u : ℂ)))‖ ≤
        (9 * ((j + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * Real.pi * (j : ℝ))) * Real.exp (-2 * Real.pi * u) := by
      intro j
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * ((x : ℂ) + Complex.I * (u : ℂ)) =
          (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (u : ℂ))) := by
        push_cast; ring
      rw [harg, norm_cexp_real_mul_I_mul]
      simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      have h1 : ‖(E1.LFunction (j + 1) : ℂ)‖ / ((j + 1 : ℕ) : ℝ) ≤ 9 * ((j + 1 : ℕ) : ℝ) ^ 3 :=
        (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos j)).trans
          (LFunction_E1_norm_le (j + 1) (by omega))
      rw [mul_assoc (9 * ((j + 1 : ℕ) : ℝ) ^ 3), ← Real.exp_add]
      apply mul_le_mul h1 ?_ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      push_cast
      have hnn : 0 ≤ 2 * Real.pi * (j : ℝ) := by positivity
      nlinarith
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hdom
    calc ‖∑' j : ℕ, _‖ ≤ ∑' j : ℕ, _ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j : ℕ, _ := Summable.tsum_le_tsum hle hsn hdom
      _ = S * Real.exp (-2 * Real.pi * u) := tsum_mul_right
  have hlim_rhs : Tendsto (fun u : ℝ => S * Real.exp (-2 * Real.pi * u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -2 * Real.pi * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
    simpa [Function.comp] using (Real.tendsto_exp_atBot.comp h1).const_mul S
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun u hu => hbound u hu⟩) hlim_rhs

/-- Integral representation `periodG (r + I * u) = 2π * ∫ t in Ioi u, thetaE1 (r + I * t)` for `u > 0`. -/
theorem periodG_eq_integral (r : ℚ) {u : ℝ} (hu : 0 < u) :
    periodG ((r : ℂ) + Complex.I * (u : ℂ)) =
      2 * (Real.pi : ℂ) * ∫ t in Set.Ioi u, thetaE1 ((r : ℂ) + Complex.I * (t : ℂ)) := by
  let φ : ℝ → ℂ := fun t => thetaE1 ((r : ℂ) + Complex.I * (t : ℂ))
  have hφ_int : IntegrableOn φ (Set.Ioi (0 : ℝ)) := integrableOn_thetaE1_Ioi r
  have hφ_cont : ContinuousOn φ (Set.Ioi (0 : ℝ)) := by
    have hcast : φ = fun t : ℝ => thetaE1 (((r : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
      funext t; dsimp only [φ]; rw [Complex.ofReal_ratCast]
    rw [hcast]; exact continuousOn_thetaE1_vertical (r : ℝ)
  let D : ℝ → ℂ := fun t =>
    periodG ((r : ℂ) + Complex.I * (t : ℂ)) - 2 * (Real.pi : ℂ) * ∫ s in Set.Ioi t, φ s
  -- For `t > 0`, `∫ s in Ioi t, φ s = (∫ s in Ioi 0, φ s) - ∫ s in (0 : ℝ)..t, φ s`.
  have hsplit_int : ∀ t : ℝ, 0 < t →
      (∫ s in Set.Ioi t, φ s) = (∫ s in Set.Ioi (0 : ℝ), φ s) - ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) t ∪ Set.Ioi t := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hs
        by_cases hle : s ≤ t
        · exact Or.inl ⟨hs, hle⟩
        · exact Or.inr (by linarith)
      · rintro (⟨hs, _⟩ | hs) <;> linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioi t) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1.2 hs2
    have h1 : IntegrableOn φ (Set.Ioc (0 : ℝ) t) :=
      hφ_int.mono_set (fun s hs => Set.mem_Ioi.mpr hs.1)
    have h2 : IntegrableOn φ (Set.Ioi t) :=
      hφ_int.mono_set (Set.Ioi_subset_Ioi ht.le)
    have hadd : (∫ s in Set.Ioi (0 : ℝ), φ s) =
        (∫ s in Set.Ioc (0 : ℝ) t, φ s) + (∫ s in Set.Ioi t, φ s) := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2]
    rw [intervalIntegral.integral_of_le ht.le]
    linear_combination -hadd
  -- `HasDerivAt D 0 t` for every `t > 0`.
  have hD_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt D 0 t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hτ : 0 < ((r : ℂ) + Complex.I * (t : ℂ)).im := by simp [ht0]
    have harg_deriv : HasDerivAt (fun s : ℝ => (r : ℂ) + Complex.I * (s : ℂ)) Complex.I t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.const_mul Complex.I).const_add (r : ℂ)
    have hG_deriv : HasDerivAt (fun s : ℝ => periodG ((r : ℂ) + Complex.I * (s : ℂ)))
        (-2 * (Real.pi : ℂ) * φ t) t := by
      have hc' := ((hasDerivAt_periodG hτ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t harg_deriv
      refine hc'.congr_deriv ?_
      change Complex.I * (2 * (Real.pi : ℂ) * Complex.I * thetaE1 ((r : ℂ) + Complex.I * (t : ℂ))) =
        -2 * (Real.pi : ℂ) * φ t
      dsimp only [φ]
      calc Complex.I * (2 * (Real.pi : ℂ) * Complex.I * thetaE1 ((r : ℂ) + Complex.I * (t : ℂ)))
          = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * thetaE1 ((r : ℂ) + Complex.I * (t : ℂ)) := by ring
        _ = -2 * (Real.pi : ℂ) * thetaE1 ((r : ℂ) + Complex.I * (t : ℂ)) := by rw [Complex.I_mul_I]; ring
    have hInt_deriv : HasDerivAt (fun s : ℝ => ∫ x in (0 : ℝ)..s, φ x) (φ t) t := by
      have hint : IntervalIntegrable φ volume 0 t :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le |>.mpr
          (hφ_int.mono_set fun s hs => Set.mem_Ioi.mpr hs.1)
      have hcont_at : ContinuousAt φ t :=
        hφ_cont.continuousAt (isOpen_Ioi.mem_nhds ht)
      exact intervalIntegral.integral_hasDerivAt_right hint
        (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht) hcont_at
    have hIoi_deriv : HasDerivAt (fun s : ℝ => ∫ x in Set.Ioi s, φ x) (-φ t) t := by
      have h1 : HasDerivAt (fun s : ℝ => (∫ x in Set.Ioi (0 : ℝ), φ x) - ∫ x in (0 : ℝ)..s, φ x) (-φ t) t :=
        ((hasDerivAt_const t (∫ x in Set.Ioi (0 : ℝ), φ x)).sub hInt_deriv).congr_deriv (by ring)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact hsplit_int s hs
    have hD_d := hG_deriv.sub (hIoi_deriv.const_mul (2 * (Real.pi : ℂ)))
    have hzero : (-2 * (Real.pi : ℂ) * φ t) - 2 * (Real.pi : ℂ) * (-φ t) = 0 := by ring
    rw [← hzero]
    exact hD_d
  -- `D` is constant on `Set.Ioi 0`.
  have hD_const : ∀ t ∈ Set.Ioi (0 : ℝ), D t = D u := fun t ht =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hD_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hD_deriv x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt hx)]
        ext; simp)
      ht hu
  -- `D t → 0` as `t → ∞`.
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    have hG_lim : Tendsto (fun t : ℝ => periodG ((r : ℂ) + Complex.I * (t : ℂ))) atTop (𝓝 0) := by
      have hcast : (fun t : ℝ => periodG ((r : ℂ) + Complex.I * (t : ℂ))) =
          (fun t : ℝ => periodG (((r : ℝ) : ℂ) + Complex.I * (t : ℂ))) := by
        funext t; norm_cast
      rw [hcast]; exact tendsto_periodG_imag_atTop (r : ℝ)
    have hInt_lim : Tendsto (fun t : ℝ => ∫ s in Set.Ioi t, φ s) atTop (𝓝 0) := by
      obtain ⟨C_inf, _, hC⟩ := thetaE1_large_u_bound
      have hbd : ∀ t : ℝ, 1 ≤ t → ‖∫ s in Set.Ioi t, φ s‖ ≤ C_inf / (2 * Real.pi) * Real.exp (-2 * Real.pi * t) := by
        intro t ht
        have hdom : IntegrableOn (fun s : ℝ => C_inf * Real.exp (-2 * Real.pi * s)) (Set.Ioi t) :=
          (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -2 * Real.pi < 0) t).const_mul C_inf
        have h1 : ‖∫ s in Set.Ioi t, φ s‖ ≤ ∫ s in Set.Ioi t, C_inf * Real.exp (-2 * Real.pi * s) := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on (hφ_int.mono_set (Set.Ioi_subset_Ioi (by linarith))).norm hdom
            measurableSet_Ioi fun s hs => ?_
          have hs1 : 1 ≤ s := by linarith [Set.mem_Ioi.mp hs]
          have hcs := hC (r : ℝ) s hs1
          simpa only [φ, Complex.ofReal_ratCast] using hcs
        have hval : (∫ s in Set.Ioi t, C_inf * Real.exp (-2 * Real.pi * s)) =
            C_inf / (2 * Real.pi) * Real.exp (-2 * Real.pi * t) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [Real.pi_pos] : -2 * Real.pi < 0) t]
          ring
        linarith
      have hlim_rhs : Tendsto (fun t : ℝ => C_inf / (2 * Real.pi) * Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -2 * Real.pi * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
        simpa [Function.comp] using (Real.tendsto_exp_atBot.comp h1).const_mul (C_inf / (2 * Real.pi))
      exact squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun t ht => hbd t ht⟩) hlim_rhs
    simpa only [D, mul_zero, sub_zero] using hG_lim.sub (hInt_lim.const_mul (2 * (Real.pi : ℂ)))
  have hD_const_lim : Tendsto D atTop (𝓝 (D u)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t (ht : 1 ≤ t) =>
      (hD_const t (Set.mem_Ioi.mpr (by linarith))).symm⟩)
  have hDu : D u = 0 := tendsto_nhds_unique hD_const_lim hD_lim
  exact sub_eq_zero.mp hDu

/-- The period map `M : ℚ → ℂ` defined by the vertical cusp integral `2π * ∫_0^∞ Θ(r + it) dt`. -/
noncomputable def periodM (r : ℚ) : ℂ :=
  2 * (Real.pi : ℂ) * ∫ t in Set.Ioi (0 : ℝ), thetaE1 ((r : ℂ) + Complex.I * (t : ℂ))

/-- Vertical limit `periodG (r + I * u) → periodM r` as `u → 0+`. -/
theorem tendsto_periodG_vertical (r : ℚ) :
    Tendsto (fun u : ℝ => periodG ((r : ℂ) + Complex.I * (u : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (periodM r)) := by
  let φ : ℝ → ℂ := fun t => thetaE1 ((r : ℂ) + Complex.I * (t : ℂ))
  have hφ_int : IntegrableOn φ (Set.Ioi (0 : ℝ)) := integrableOn_thetaE1_Ioi r
  obtain ⟨M_r, _, hM⟩ := thetaE1_cusp_bounded r
  have hdiff_lim : Tendsto (fun u : ℝ => ∫ t in Set.Ioc (0 : ℝ) u, φ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbd : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖∫ t in Set.Ioc (0 : ℝ) u, φ t‖ ≤ M_r * u := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
      have h1 : ‖∫ t in Set.Ioc (0 : ℝ) u, φ t‖ ≤ ∫ _t in Set.Ioc (0 : ℝ) u, M_r := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (hφ_int.mono_set (fun t ht => Set.mem_Ioi.mpr ht.1)).norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht => ?_
        exact hM t ht.1 (ht.2.trans hu.2.le)
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu.1.le,
        smul_eq_mul, mul_comm] at h1
      exact h1
    have hlim0 : Tendsto (fun u : ℝ => M_r * u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        have hc : ContinuousAt (fun u : ℝ => M_r * u) 0 := continuousAt_const.mul continuousAt_id
        simpa using hc.tendsto)
    exact squeeze_zero_norm' hbd hlim0
  have hIoi_lim : Tendsto (fun u : ℝ => ∫ t in Set.Ioi u, φ t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioi (0 : ℝ), φ t)) := by
    have h1 : Tendsto (fun u : ℝ => (∫ t in Set.Ioi (0 : ℝ), φ t) - ∫ t in Set.Ioc (0 : ℝ) u, φ t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioi (0 : ℝ), φ t)) := by
      simpa using tendsto_const_nhds.sub hdiff_lim
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) u ∪ Set.Ioi u := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hs
        by_cases hle : s ≤ u
        · exact Or.inl ⟨hs, hle⟩
        · exact Or.inr (by linarith)
      · rintro (⟨hs, _⟩ | hs) <;> linarith [Set.mem_Ioi.mp hu]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) u) (Set.Ioi u) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1.2 hs2
    have hadd : (∫ t in Set.Ioi (0 : ℝ), φ t) =
        (∫ t in Set.Ioc (0 : ℝ) u, φ t) + (∫ t in Set.Ioi u, φ t) :=
      by rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hφ_int.mono_set fun s hs => Set.mem_Ioi.mpr hs.1)
        (hφ_int.mono_set (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp hu).le))]
    linear_combination hadd
  refine (hIoi_lim.const_mul (2 * (Real.pi : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (periodG_eq_integral r hu).symm

/-- Non-vanishing `periodM 0 ≠ 0`. -/
theorem periodM_zero_ne_zero : periodM 0 ≠ 0 := by
  unfold periodM
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero hpi ?_
  intro h0
  simp only [Rat.cast_zero, zero_add] at h0
  have hre0 : (∫ t in Set.Ioi (0 : ℝ), thetaE1 (Complex.I * (t : ℂ))).re = 0 := by
    rw [h0]; simp
  have hint : IntegrableOn (fun t : ℝ => thetaE1 (Complex.I * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
    simpa only [Rat.cast_zero, zero_add] using integrableOn_thetaE1_Ioi 0
  have hre_int : (∫ t in Set.Ioi (0 : ℝ), (thetaE1 (Complex.I * (t : ℂ))).re) = 0 := by
    have h1 := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h1
    exact h1.trans hre0
  have hre_integrable : IntegrableOn (fun t : ℝ => (thetaE1 (Complex.I * (t : ℂ))).re) (Set.Ioi (0 : ℝ)) :=
    Complex.reCLM.integrable_comp hint
  -- On `[1, 2] ⊂ Ioi 0`, `t ↦ (thetaE1 (I * t)).re` is continuous and strictly positive, so integral > 0!
  have hge_Icc : (∫ t in Set.Icc (1 : ℝ) 2, (thetaE1 (Complex.I * (t : ℂ))).re) ≤
      (∫ t in Set.Ioi (0 : ℝ), (thetaE1 (Complex.I * (t : ℂ))).re) := by
    refine setIntegral_mono_set hre_integrable ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (thetaE1_imag_pos ht).2.le
    · exact Eventually.of_forall fun t (ht : t ∈ Set.Icc (1 : ℝ) 2) =>
        Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp ht).1)
  have hcont_Icc : ContinuousOn (fun t : ℝ => (thetaE1 (Complex.I * (t : ℂ))).re) (Set.Icc (1 : ℝ) 2) := by
    have hc : ContinuousOn (fun t : ℝ => thetaE1 (Complex.I * (t : ℂ))) (Set.Icc (1 : ℝ) 2) := by
      have h1 := (continuousOn_thetaE1_vertical 0).mono
        (fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (Set.mem_Icc.mp ht).1) : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0)
      simpa only [Complex.ofReal_zero, zero_add] using h1
    exact Complex.continuous_re.comp_continuousOn hc
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num, by norm_num⟩ hcont_Icc
  have hmin_pos : 0 < (thetaE1 (Complex.I * (t₀ : ℂ))).re :=
    (thetaE1_imag_pos (by linarith [ht₀.1])).2
  have hlow : (thetaE1 (Complex.I * (t₀ : ℂ))).re ≤
      ∫ t in Set.Icc (1 : ℝ) 2, (thetaE1 (Complex.I * (t : ℂ))).re := by
    have h1 : (∫ _t in Set.Icc (1 : ℝ) 2, (thetaE1 (Complex.I * (t₀ : ℂ))).re) ≤
        ∫ t in Set.Icc (1 : ℝ) 2, (thetaE1 (Complex.I * (t : ℂ))).re :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hre_integrable.mono_set fun t ht => Set.mem_Ioi.mpr (by linarith [ht.1]))
        measurableSet_Icc (fun t ht => hmin ht)
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul] at h1
    linarith
  linarith

/-- Global identity `periodG z + periodG (-1 / (32 * z)) = periodM 0` for all `0 < z.im`. -/
theorem periodG_add_inv_eq_periodM_zero {z : ℂ} (hz : 0 < z.im) :
    periodG z + periodG (-1 / (32 * z)) = periodM 0 := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  let H : ℂ → ℂ := fun w => periodG w + periodG (-1 / (32 * w))
  have hH_deriv : ∀ w ∈ U, HasDerivAt H 0 w := by
    intro w hw
    have hw_im : 0 < w.im := hw
    have hw0 : w ≠ 0 := fun h => by rw [h] at hw_im; simp at hw_im
    have hinv_im : 0 < (-1 / (32 * w)).im := by
      rw [show -1 / (32 * w) = (-1 / 32 : ℂ) * w⁻¹ by field_simp [hw0],
        Complex.mul_im, Complex.inv_im]
      simp only [neg_div, neg_re, div_ofNat_re, one_re, neg_im, div_ofNat_im, one_im, zero_div,
        neg_zero, zero_mul, add_zero]
      have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
      have hpos : 0 < w.im / Complex.normSq w := div_pos hw_im hns
      linarith
    have hinv_deriv : HasDerivAt (fun x : ℂ => -1 / (32 * x)) (1 / (32 * w ^ 2)) w := by
      have h1 : HasDerivAt (fun x : ℂ => x⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
      have h2 := h1.const_mul (-1 / 32 : ℂ)
      have heq : (fun x : ℂ => (-1 / 32 : ℂ) * x⁻¹) = (fun x : ℂ => -1 / (32 * x)) := by
        funext x; ring
      rw [heq] at h2
      have hval : (-1 / 32 : ℂ) * -(w ^ 2)⁻¹ = 1 / (32 * w ^ 2) := by
        have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
        field_simp [hw2]
      rwa [hval] at h2
    have hcomp := (hasDerivAt_periodG hinv_im).comp w hinv_deriv
    have hsum := (hasDerivAt_periodG hw_im).add hcomp
    have hzero : 2 * (Real.pi : ℂ) * Complex.I * thetaE1 w +
        2 * (Real.pi : ℂ) * Complex.I * thetaE1 (-1 / (32 * w)) * (1 / (32 * w ^ 2)) = 0 := by
      rw [thetaE1_atkin_lehner hw_im]
      have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
      field_simp [hw2]; ring
    rwa [hzero] at hsum
  have hH_const : ∀ w ∈ U, H w = H z := fun w hw =>
    hU_conv.is_const_of_fderivWithin_eq_zero
      (fun x hx => (hH_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hH_deriv x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hU_open.uniqueDiffWithinAt hx)]
        ext; simp)
      hw hz
  -- Evaluate the constant by letting `w = I * t` with `t → ∞`!
  have hlim1 : Tendsto (fun t : ℝ => periodG (Complex.I * (t : ℂ))) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, zero_add] using tendsto_periodG_imag_atTop 0
  have hlim2 : Tendsto (fun t : ℝ => periodG (-1 / (32 * (Complex.I * (t : ℂ))))) atTop (𝓝 (periodM 0)) := by
    have hmap : Tendsto (fun t : ℝ => 1 / (32 * t)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      · exact eventually_atTop.mpr ⟨1, fun t ht => Set.mem_Ioi.mpr (by positivity)⟩
    have hcomp := (tendsto_periodG_vertical 0).comp hmap
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    dsimp only [Function.comp_apply]
    congr 1
    push_cast
    field_simp [Complex.I_ne_zero, ht0]
    rw [zero_mul, zero_mul, zero_add, Complex.I_mul_I]
  have hlimH : Tendsto (fun t : ℝ => H (Complex.I * (t : ℂ))) atTop (𝓝 (periodM 0)) := by
    simpa only [H, zero_add] using hlim1.add hlim2
  have hlimC : Tendsto (fun t : ℝ => H (Complex.I * (t : ℂ))) atTop (𝓝 (H z)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht =>
      (hH_const (Complex.I * (t : ℂ)) (by simp [U]; linarith)).symm⟩)
  exact tendsto_nhds_unique hlimC hlimH

/-- Atkin-Lehner modular relation for cusp periods: `periodM r + periodM (-1 / (32 * r)) = periodM 0`. -/
theorem periodM_add_inv {r : ℚ} (hr : r ≠ 0) :
    periodM r + periodM (-1 / (32 * r)) = periodM 0 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := thetaE1_uniform_small_u_bound
  let rR : ℝ := (r : ℝ)
  have hrR : rR ≠ 0 := Rat.cast_ne_zero.mpr hr
  let w₀ : ℚ := -1 / (32 * r)
  -- For `ε > 0`, `-1 / (32 * (r + I * ε)) = (w₀ + δ₁(ε)) + I * δ₂(ε)` with `δ₁ = O(ε^2)`, `δ₂ = ε / (32*(r^2+ε^2))`.
  let δ₁ : ℝ → ℝ := fun ε => ε ^ 2 / (32 * rR * (rR ^ 2 + ε ^ 2))
  let δ₂ : ℝ → ℝ := fun ε => ε / (32 * (rR ^ 2 + ε ^ 2))
  have hw_eq : ∀ ε : ℝ, 0 < ε →
      -1 / (32 * ((r : ℂ) + Complex.I * (ε : ℂ))) =
      (((w₀ : ℂ) + (δ₁ ε : ℂ)) + Complex.I * (δ₂ ε : ℂ)) := by
    intro ε hε
    have hden_pos : 0 < rR ^ 2 + ε ^ 2 := by positivity
    have hrz : (r : ℂ) + Complex.I * (ε : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this; linarith
    have hrC : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hr
    have hdenC : (r : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((rR ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      dsimp only [rR] at this
      simpa using this
    dsimp only [w₀, δ₁, δ₂, rR]
    push_cast
    field_simp [hrz, hrC, hdenC]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -((r : ℂ) * (ε : ℂ) ^ 2) * hI2
  -- Horizontal segment difference `‖periodG ((w₀ + δ₁ ε) + I * δ₂ ε) - periodG (w₀ + I * δ₂ ε)‖ → 0` as `ε → 0+`!
  have hhoriz_lim : Tendsto (fun ε : ℝ =>
      periodG (((w₀ : ℂ) + (δ₁ ε : ℂ)) + Complex.I * (δ₂ ε : ℂ)) -
      periodG ((w₀ : ℂ) + Complex.I * (δ₂ ε : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let ε₀ : ℝ := min 1 (32 * rR ^ 2)
    have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖periodG (((w₀ : ℂ) + (δ₁ ε : ℂ)) + Complex.I * (δ₂ ε : ℂ)) -
          periodG ((w₀ : ℂ) + Complex.I * (δ₂ ε : ℂ))‖ ≤
        (2 * Real.pi * C₀ * (32 * (rR ^ 2 + 1)) ^ (3 / 2 : ℝ) / (32 * |rR| * rR ^ 2)) * ε ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
      have hδ₂_pos : 0 < δ₂ ε := by dsimp only [δ₂]; positivity
      have hδ₂_le1 : δ₂ ε ≤ 1 := by
        dsimp only [δ₂]
        rw [div_le_one (by positivity)]
        have h1 : ε ≤ 32 * rR ^ 2 := hε.2.le.trans (min_le_right _ _)
        nlinarith [sq_nonneg ε]
      -- Apply MVT to `t ↦ periodG ((w₀ + t) + I * δ₂ ε)` on `segment ℝ 0 (δ₁ ε)` (or `uIcc 0 (δ₁ ε)`).
      let F : ℝ → ℂ := fun t => periodG ((((w₀ : ℝ) + t : ℝ) : ℂ) + Complex.I * (δ₂ ε : ℂ))
      have hF_deriv : ∀ t : ℝ, HasDerivAt F
          (2 * (Real.pi : ℂ) * Complex.I * thetaE1 ((((w₀ : ℝ) + t : ℝ) : ℂ) + Complex.I * (δ₂ ε : ℂ))) t := by
        intro t
        have hτ : 0 < ((((w₀ : ℝ) + t : ℝ) : ℂ) + Complex.I * (δ₂ ε : ℂ)).im := by simp [hδ₂_pos]
        have harg : HasDerivAt (fun s : ℝ => ((((w₀ : ℝ) + s : ℝ) : ℂ) + Complex.I * (δ₂ ε : ℂ))) 1 t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ => (((w₀ : ℝ) : ℂ) + (s : ℂ)) + Complex.I * (δ₂ ε : ℂ)) 1 t := by
            simpa using (h1.const_add ((w₀ : ℝ) : ℂ)).add_const (Complex.I * (δ₂ ε : ℂ))
          convert h2 using 1
          funext s; push_cast; rfl
        have hc := ((hasDerivAt_periodG hτ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t harg
        refine hc.congr_deriv ?_
        change (1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * thetaE1 ((((w₀ : ℝ) + t : ℝ) : ℂ) + Complex.I * (δ₂ ε : ℂ))) = _
        rw [one_mul]
      have hF_bound : ∀ t ∈ Set.uIcc (0 : ℝ) (δ₁ ε),
          ‖deriv F t‖ ≤ 2 * Real.pi * C₀ * (δ₂ ε) ^ (-(3 / 2 : ℝ)) := by
        intro t _
        rw [(hF_deriv t).deriv, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
        have h1 := mul_le_mul_of_nonneg_left (hC₀ ((w₀ : ℝ) + t) (δ₂ ε) hδ₂_pos hδ₂_le1) h2pi
        linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hF_deriv t).differentiableAt) hF_bound (convex_uIcc 0 (δ₁ ε))
        Set.left_mem_uIcc Set.right_mem_uIcc
      have hF_eq : F (δ₁ ε) - F 0 =
          periodG (((w₀ : ℂ) + (δ₁ ε : ℂ)) + Complex.I * (δ₂ ε : ℂ)) -
          periodG ((w₀ : ℂ) + Complex.I * (δ₂ ε : ℂ)) := by
        dsimp only [F]; push_cast; simp
      rw [hF_eq, sub_zero, Real.norm_eq_abs] at hmvt
      -- Bound `(δ₂ ε)^(-3/2) * |δ₁ ε|`.
      have hδ₂_inv : (δ₂ ε) ^ (-(3 / 2 : ℝ)) ≤ (32 * (rR ^ 2 + 1)) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
        dsimp only [δ₂]
        rw [Real.div_rpow hε_pos.le (by positivity), Real.rpow_neg hε_pos.le,
          Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
        have hle_den : 32 * (rR ^ 2 + ε ^ 2) ≤ 32 * (rR ^ 2 + 1) := by nlinarith
        have hrp := Real.rpow_le_rpow (by positivity) hle_den (by norm_num : (0 : ℝ) ≤ 3 / 2)
        gcongr
      have hδ₁_le : |δ₁ ε| ≤ ε ^ 2 / (32 * |rR| * rR ^ 2) := by
        dsimp only [δ₁]
        rw [abs_div, abs_of_nonneg (sq_nonneg ε), abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32), abs_of_pos (by positivity : 0 < rR ^ 2 + ε ^ 2)]
        exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ε]) (by positivity))
      have hpow_comb : ε ^ (-(3 / 2 : ℝ)) * ε ^ 2 = ε ^ (1 / 2 : ℝ) := by
        rw [show ε ^ 2 = ε ^ (2 : ℝ) from (Real.rpow_two ε).symm, ← Real.rpow_add hε_pos]; norm_num
      calc ‖periodG (((w₀ : ℂ) + (δ₁ ε : ℂ)) + Complex.I * (δ₂ ε : ℂ)) -
              periodG ((w₀ : ℂ) + Complex.I * (δ₂ ε : ℂ))‖
          ≤ 2 * Real.pi * C₀ * (δ₂ ε) ^ (-(3 / 2 : ℝ)) * |δ₁ ε| := hmvt
        _ ≤ 2 * Real.pi * C₀ * ((32 * (rR ^ 2 + 1)) ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ))) *
              (ε ^ 2 / (32 * |rR| * rR ^ 2)) := by gcongr
        _ = (2 * Real.pi * C₀ * (32 * (rR ^ 2 + 1)) ^ (3 / 2 : ℝ) / (32 * |rR| * rR ^ 2)) *
              (ε ^ (-(3 / 2 : ℝ)) * ε ^ 2) := by ring
        _ = (2 * Real.pi * C₀ * (32 * (rR ^ 2 + 1)) ^ (3 / 2 : ℝ) / (32 * |rR| * rR ^ 2)) *
              ε ^ (1 / 2 : ℝ) := by rw [hpow_comb]
    have hlim_rhs : Tendsto (fun ε : ℝ =>
        (2 * Real.pi * C₀ * (32 * (rR ^ 2 + 1)) ^ (3 / 2 : ℝ) / (32 * |rR| * rR ^ 2)) * ε ^ (1 / 2 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ => ε ^ (1 / 2 : ℝ)) :=
          continuous_id.rpow_const fun _ => Or.inr (by norm_num)
        simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt (x := (0 : ℝ)))
      simpa only [mul_zero] using h1.const_mul _
    exact squeeze_zero_norm' hbd hlim_rhs
  -- Vertical limit along `w₀ + I * δ₂ ε` as `ε → 0+`.
  have hδ₂_lim : Tendsto δ₂ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt δ₂ 0 := by
        dsimp only [δ₂]
        have hden : 32 * (rR ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
          have hr2 : 0 < rR ^ 2 := sq_pos_of_ne_zero hrR
          linarith
        exact continuousAt_id.div (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) hden
      simpa [δ₂] using tendsto_nhdsWithin_of_tendsto_nhds hc
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := Set.mem_Ioi.mp hε
      have hr2 : 0 < rR ^ 2 := sq_pos_of_ne_zero hrR
      exact Set.mem_Ioi.mpr (by dsimp only [δ₂]; positivity)
  have hvert_w₀ : Tendsto (fun ε : ℝ => periodG ((w₀ : ℂ) + Complex.I * (δ₂ ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (periodM w₀)) :=
    (tendsto_periodG_vertical w₀).comp hδ₂_lim
  have hinv_lim : Tendsto (fun ε : ℝ => periodG (-1 / (32 * ((r : ℂ) + Complex.I * (ε : ℂ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (periodM w₀)) := by
    have hsum := hhoriz_lim.add hvert_w₀
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hw_eq ε hε, sub_add_cancel]
  have hsum_lim : Tendsto (fun ε : ℝ =>
      periodG ((r : ℂ) + Complex.I * (ε : ℂ)) + periodG (-1 / (32 * ((r : ℂ) + Complex.I * (ε : ℂ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (periodM r + periodM w₀)) :=
    (tendsto_periodG_vertical r).add hinv_lim
  have hconst_lim : Tendsto (fun ε : ℝ =>
      periodG ((r : ℂ) + Complex.I * (ε : ℂ)) + periodG (-1 / (32 * ((r : ℂ) + Complex.I * (ε : ℂ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (periodM 0)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (periodG_add_inv_eq_periodM_zero (by simp [Set.mem_Ioi.mp hε])).symm)
  exact tendsto_nhds_unique hsum_lim hconst_lim

/-- Quarter-shift relation `periodM (r + k/4) = I^(k % 4).toNat * periodM r`. -/
theorem periodM_add_quarter (r : ℚ) (k : ℤ) :
    periodM (r + (k : ℚ) / 4) = Complex.I ^ (k % 4).toNat * periodM r := by
  have hpoint : ∀ u : ℝ, 0 < u →
      periodG (((r + (k : ℚ) / 4 : ℚ) : ℂ) + Complex.I * (u : ℂ)) =
      Complex.I ^ (k % 4).toNat * periodG ((r : ℂ) + Complex.I * (u : ℂ)) := by
    intro u _
    unfold periodG
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases ha : E1.LFunction (j + 1) = 0
    · simp [ha]
    · have hmod4 : (j + 1) % 4 = 1 := LFunction_E1_mod_four_eq_one (by omega) ha
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) *
            (((r + (k : ℚ) / 4 : ℚ) : ℂ) + Complex.I * (u : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) * ((r : ℂ) + Complex.I * (u : ℂ)) +
          ((j + 1 : ℕ) : ℂ) * (k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add]
      have hexp_k : Complex.exp (((j + 1 : ℕ) : ℂ) * (k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I)) =
          Complex.I ^ (k % 4).toNat := by
        have hjk : (((j + 1 : ℕ) : ℂ) * (k : ℂ)) = ((((j + 1 : ℕ) : ℤ) * k : ℤ) : ℂ) := by
          push_cast; rfl
        rw [hjk, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
        have hdiv : ((j + 1 : ℕ) : ℤ) * k = 4 * (((j + 1 : ℕ) : ℤ) * k / 4) + (((j + 1 : ℕ) : ℤ) * k % 4) :=
          (Int.mul_ediv_add_emod _ 4).symm
        have hrem : (((j + 1 : ℕ) : ℤ) * k) % 4 = k % 4 := by
          rw [Int.mul_emod, show ((j + 1 : ℕ) : ℤ) % 4 = 1 by omega, one_mul, Int.emod_emod]
        rw [hdiv, hrem, zpow_add₀ Complex.I_ne_zero, zpow_mul,
          show (Complex.I : ℂ) ^ (4 : ℤ) = 1 by simp, one_zpow, one_mul]
        have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
        conv_lhs => rw [← Int.toNat_of_nonneg hnn]
        rw [zpow_natCast]
      rw [hexp_k]; ring
  have h1 := tendsto_periodG_vertical (r + (k : ℚ) / 4)
  have h2 := ((tendsto_periodG_vertical r).const_mul (Complex.I ^ (k % 4).toNat)).congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hpoint u hu).symm)
  exact tendsto_nhds_unique h1 h2

end AnalyticTheta

end E27BasePeriods

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2.H1 := by
  dsimp only [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2.H1]
  refine ⟨E27BasePeriods.periodM, E27BasePeriods.periodM_zero_ne_zero,
    E27BasePeriods.periodM_add_quarter, fun r hr => E27BasePeriods.periodM_add_inv hr, ?_, ?_⟩
  · intro r y hy
    have hτ : 0 < ((r : ℂ) + Complex.I * ((y / (2 * Real.pi) : ℝ) : ℂ)).im := by
      simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
      positivity
    refine (E27BasePeriods.summable_periodG_of_im_pos hτ).congr fun j => ?_
    dsimp only [E27BasePeriods.E1]
    rw [mul_assoc ((({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 } : WeierstrassCurve ℚ).LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ)),
      ← Complex.exp_add]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring_nf; rw [Complex.I_sq]; ring
  · intro r
    have hmap : Filter.Tendsto (fun y : ℝ => y / (2 * Real.pi)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun y : ℝ => y / (2 * Real.pi)) 0 :=
          continuousAt_id.div_const _
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact Set.mem_Ioi.mpr (div_pos hy (by positivity))
    refine ((E27BasePeriods.tendsto_periodG_vertical r).comp hmap).congr fun y => ?_
    dsimp only [Function.comp_apply, E27BasePeriods.periodG, E27BasePeriods.E1]
    refine tsum_congr fun j => ?_
    rw [mul_assoc ((({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 } : WeierstrassCurve ℚ).LFunction (j + 1) : ℂ) / ((j + 1 : ℕ) : ℂ)),
      ← Complex.exp_add]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring_nf; rw [Complex.I_sq]; ring
