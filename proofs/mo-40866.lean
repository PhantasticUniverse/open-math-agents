import OMAStatements.S_mo_40866

namespace OMA_mo_40866_Helper

private def wordOfNat (k : ℕ) : List (Fin 2) :=
  List.replicate k (0 : Fin 2) ++ [1]

private def natOfInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

private def intOfNat (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 + 1 : ℕ) : ℤ))

private lemma intOfNat_natOfInt (z : ℤ) : intOfNat (natOfInt z) = z := by
  unfold natOfInt intOfNat
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · omega

private lemma natOfInt_intOfNat (n : ℕ) : natOfInt (intOfNat n) = n := by
  unfold natOfInt intOfNat
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · omega

private def intEquivNat : ℤ ≃ ℕ where
  toFun := natOfInt
  invFun := intOfNat
  left_inv := intOfNat_natOfInt
  right_inv := natOfInt_intOfNat

private lemma wordOfNat_inj : Function.Injective wordOfNat := by
  intro a b h
  have hlen := congrArg List.length h
  simp only [wordOfNat, List.length_append, List.length_replicate, List.length_singleton] at hlen
  omega

private def decodeWord : List (Fin 2) → Option ℕ
  | [1] => some 0
  | 0 :: t => (decodeWord t).map (· + 1)
  | _ => none

private lemma decodeWord_wordOfNat (k : ℕ) : decodeWord (wordOfNat k) = some k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change decodeWord (0 :: wordOfNat k) = some (k + 1)
    simp only [decodeWord, ih, Option.map_some]

private lemma wordOfNat_decodeWord {w : List (Fin 2)} {k : ℕ} (h : decodeWord w = some k) :
    w = wordOfNat k := by
  induction w generalizing k with
  | nil => simp [decodeWord] at h
  | cons a t ih =>
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, decodeWord, Option.map_eq_some_iff] at h
      rcases h with ⟨k', hk', rfl⟩
      simp only [wordOfNat, List.replicate_succ, List.cons_append]
      congr 1
      exact ih hk'
    · cases t with
      | nil =>
        simp only [Fin.mk_one, Fin.isValue, decodeWord, Option.some.injEq] at h
        subst h
        rfl
      | cons b t' =>
        simp [decodeWord] at h

private def shiftWord (d : ℤ) (w : List (Fin 2)) : List (Fin 2) :=
  match decodeWord w with
  | some k => wordOfNat (intEquivNat (intEquivNat.symm k + d))
  | none => w

private lemma shiftWord_zero (w : List (Fin 2)) : shiftWord 0 w = w := by
  unfold shiftWord
  cases h : decodeWord w with
  | none => rfl
  | some k =>
    simp only [add_zero, Equiv.apply_symm_apply]
    exact (wordOfNat_decodeWord h).symm

private lemma shiftWord_add (d₁ d₂ : ℤ) (w : List (Fin 2)) :
    shiftWord (d₁ + d₂) w = shiftWord d₁ (shiftWord d₂ w) := by
  unfold shiftWord
  cases h : decodeWord w with
  | none => simp [h]
  | some k =>
    simp only [decodeWord_wordOfNat, Equiv.symm_apply_apply]
    congr 2
    ring

private def shiftPerm (g : Multiplicative ℤ) : Equiv.Perm (List (Fin 2)) where
  toFun := shiftWord (Multiplicative.toAdd g)
  invFun := shiftWord (-(Multiplicative.toAdd g))
  left_inv w := by rw [← shiftWord_add, neg_add_cancel, shiftWord_zero]
  right_inv w := by rw [← shiftWord_add, add_neg_cancel, shiftWord_zero]

private def actionHom : Multiplicative ℤ →* Equiv.Perm (List (Fin 2)) where
  toFun := shiftPerm
  map_one' := Equiv.ext fun w => shiftWord_zero w
  map_mul' g₁ g₂ := Equiv.ext fun w =>
    shiftWord_add (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) w

private lemma wordOfNat_lex_succ (k : ℕ) :
    List.Lex (· < ·) (wordOfNat (k + 1)) (wordOfNat k) := by
  induction k with
  | zero =>
    exact List.Lex.rel (by decide : (0 : Fin 2) < 1)
  | succ k ih =>
    exact List.Lex.cons ih

private lemma lex_asymm {u v : List (Fin 2)} (h1 : List.Lex (· < ·) u v)
    (h2 : List.Lex (· < ·) v u) : False := by
  induction h1 with
  | nil => cases h2
  | rel hab =>
    cases h2 with
    | rel hba => exact lt_asymm hab hba
    | cons _ => exact lt_irrefl _ hab
  | cons _ ih =>
    cases h2 with
    | rel hba => exact lt_irrefl _ hba
    | cons h2' => exact ih h2'

end OMA_mo_40866_Helper

theorem OMA.solution : type_of% @OMA.S_mo_40866.main := by
  refine ⟨OMA_mo_40866_Helper.actionHom, OMA_mo_40866_Helper.wordOfNat 0, ?_⟩
  rintro ⟨u, ⟨g, hg⟩, hmin⟩
  have hu : u = OMA_mo_40866_Helper.wordOfNat
      (OMA_mo_40866_Helper.intEquivNat (OMA_mo_40866_Helper.intEquivNat.symm 0 + Multiplicative.toAdd g)) := by
    rw [← hg]
    simp [OMA_mo_40866_Helper.actionHom, OMA_mo_40866_Helper.shiftPerm,
      OMA_mo_40866_Helper.shiftWord, OMA_mo_40866_Helper.decodeWord_wordOfNat]
  set k : ℕ := OMA_mo_40866_Helper.intEquivNat
    (OMA_mo_40866_Helper.intEquivNat.symm 0 + Multiplicative.toAdd g)
  set v : List (Fin 2) := OMA_mo_40866_Helper.wordOfNat (k + 1)
  have hv_orb : ∃ g' : Multiplicative ℤ,
      OMA_mo_40866_Helper.actionHom g' (OMA_mo_40866_Helper.wordOfNat 0) = v := by
    refine ⟨Multiplicative.ofAdd
      (OMA_mo_40866_Helper.intEquivNat.symm (k + 1) - OMA_mo_40866_Helper.intEquivNat.symm 0), ?_⟩
    simp [OMA_mo_40866_Helper.actionHom, OMA_mo_40866_Helper.shiftPerm,
      OMA_mo_40866_Helper.shiftWord, OMA_mo_40866_Helper.decodeWord_wordOfNat, v]
  have hv_ne : v ≠ u := by
    rw [hu]
    intro heq
    have := OMA_mo_40866_Helper.wordOfNat_inj heq
    omega
  have h1 : List.Lex (· < ·) u v := hmin v hv_orb hv_ne
  have h2 : List.Lex (· < ·) v u := by
    rw [hu]
    exact OMA_mo_40866_Helper.wordOfNat_lex_succ k
  exact OMA_mo_40866_Helper.lex_asymm h1 h2
