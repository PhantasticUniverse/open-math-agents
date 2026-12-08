import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
Proof of `SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H2.R1.H1.R1.H2.R1.H1`.
-/

namespace OMA.SumnerR4H2R1H2R1H1R1H2R1H1

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1_H2_R1

/- Section 1: Computable covering checker definitions -/

def reqCapAux : List ℕ → ℕ → ℕ → ℕ
  | [], pref, best => max pref best
  | c :: cs, pref, best => reqCapAux cs (pref + c) (max best (pref + 2 * c - 2))

def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def reqCap (ps : List ℕ) : ℕ := reqCapAux (sortDesc ps) 0 0

def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

def compSumAux (edges : List (ℕ × ℕ)) (k : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, prev, cur =>
    let own := 1 + (k.getD cur 0)
    let nbrs := edges.filterMap fun (a, b) =>
      if a == cur && b != prev then some b
      else if b == cur && a != prev then some a
      else none
    own + nbrs.foldl (fun acc nxt => acc + compSumAux edges k fuel cur nxt) 0

def compSum (m : ℕ) (edges : List (ℕ × ℕ)) (k : List ℕ) (avoid start : ℕ) : ℕ :=
  compSumAux edges k m avoid start

def precompNbrs (m : ℕ) (edges : List (ℕ × ℕ)) (k : List ℕ) (r : ℕ) : List (ℕ × Bool × ℕ) :=
  let rec go (idx : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × Bool × ℕ) :=
    match es with
    | [] => []
    | (a, b) :: rest =>
      if a == r then (idx, true, compSum m edges k r b) :: go (idx + 1) rest
      else if b == r then (idx, false, compSum m edges k r a) :: go (idx + 1) rest
      else go (idx + 1) rest
  go 0 edges

def splitBasesList (nbrs : List (ℕ × Bool × ℕ)) (mask : ℕ) : List ℕ × List ℕ :=
  let rec go (ns : List (ℕ × Bool × ℕ)) (outB inB : List ℕ) : List ℕ × List ℕ :=
    match ns with
    | [] => (outB, inB)
    | (idx, fwd, sz) :: rest =>
      let bit := ((mask >>> idx) &&& 1) == 0
      if bit == fwd then go rest (sz :: outB) inB
      else go rest outB (sz :: inB)
  go nbrs [] []

def ivsForR (n : ℕ) (nbrs : List (ℕ × Bool × ℕ)) (mask kr : ℕ) : List (ℕ × ℕ) :=
  let (outB, inB) := splitBasesList nbrs mask
  let ro := reqCap outB
  let so := listSum outB
  let ri := reqCap inB
  let si := listSum inB
  (List.range (kr + 1)).map fun kpr =>
    (max ro (so + kpr), (2 * n - 3) - max ri (si + (kr - kpr)))

def checkOnePre (n : ℕ) (badPairs : List (ℕ × ℕ)) (pre : List (List (ℕ × Bool × ℕ) × ℕ)) (mask : ℕ) : Bool :=
  let ivs := pre.map fun (nbrs, kr) => ivsForR n nbrs mask kr
  let lowDs := List.range' 2 (n - 3)
  let highDs := List.range' (n + 2) (n - 6)
  let allDs := List.range' 2 (2 * n - 6)
  let okPairs := lowDs.all fun d1 => highDs.all fun d2 =>
    if badPairs.contains (d1, d2) then true
    else ivs.any fun rIvs => rIvs.all fun (lo, hi) => (lo ≤ d1 && d1 ≤ hi) || (lo ≤ d2 && d2 ≤ hi)
  let okTriples := badPairs.all fun (d1, d2) => allDs.all fun d3 =>
    if d3 == d1 || d3 == d2 then true
    else ivs.any fun rIvs => rIvs.all fun (lo, hi) =>
      (lo ≤ d1 && d1 ≤ hi) || (lo ≤ d2 && d2 ≤ hi) || (lo ≤ d3 && d3 ≤ hi)
  okPairs && okTriples

def genKAux (leaves : List ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | 1, idx, rem =>
    let lo := if leaves.contains idx then 1 else 0
    if rem ≥ lo then [[rem]] else []
  | steps + 2, idx, rem =>
    let lo := if leaves.contains idx then 1 else 0
    (List.range' lo (rem + 1 - lo)).flatMap fun v =>
      (genKAux leaves (steps + 1) (idx + 1) (rem - v)).map (v :: ·)

def genK (m : ℕ) (leaves : List ℕ) : List (List ℕ) :=
  genKAux leaves m 0 5

def checkTreeMasks (n m : ℕ) (edges : List (ℕ × ℕ)) (leaves : List ℕ) (badPairs : List (ℕ × ℕ))
    (maskStart maskCount : ℕ) : Bool :=
  (genK m leaves).all fun k =>
    let pre := (List.range m).map fun r => (precompNbrs m edges k r, k.getD r 0)
    (List.range' maskStart maskCount).all fun mask =>
      checkOnePre n badPairs pre mask

/- Section 2: Soundness of `genK`, `reqCap`, and `checkTreeMasks` -/

lemma listSum_eq_sum (l : List ℕ) : listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [listSum, ih]

lemma insertDesc_perm (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertDesc_perm x _).trans (ih.cons x)

lemma reqCapAux_ge_best (l : List ℕ) (pref best : ℕ) : best ≤ reqCapAux l pref best := by
  induction l generalizing pref best with
  | nil => exact le_max_right _ _
  | cons c cs ih => exact le_trans (le_max_left _ _) (ih _ _)

lemma reqCapAux_ge_sum (l : List ℕ) (pref best : ℕ) : pref + l.sum ≤ reqCapAux l pref best := by
  induction l generalizing pref best with
  | nil => simp [reqCapAux]
  | cons c cs ih =>
    simpa [reqCapAux, Nat.add_assoc] using ih (pref + c) (max best (pref + 2 * c - 2))

lemma reqCapAux_ge_term (l : List ℕ) (pref best : ℕ) (i : ℕ) (hi : i < l.length) :
    pref + (l.take i).sum + 2 * l[i] ≤ reqCapAux l pref best + 2 := by
  induction l generalizing pref best i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero =>
      have h1 : pref + 2 * c - 2 ≤ reqCapAux cs (pref + c) (max best (pref + 2 * c - 2)) :=
        le_trans (le_max_right _ _) (reqCapAux_ge_best cs _ _)
      simp only [List.take_zero, List.sum_nil, add_zero, List.getElem_cons_zero, reqCapAux]
      omega
    | succ j =>
      have hj : j < cs.length := by simpa using hi
      have h := ih (pref + c) (max best (pref + 2 * c - 2)) j hj
      simpa [reqCapAux, List.take_succ_cons, Nat.add_assoc] using h

lemma reqCap_ge_sum (ps : List ℕ) : listSum ps ≤ reqCap ps := by
  rw [listSum_eq_sum, reqCap]
  have hp := (sortDesc_perm ps).sum_eq
  simpa [hp] using reqCapAux_ge_sum (sortDesc ps) 0 0

lemma reqCap_ge_term (ps : List ℕ) (i : ℕ) (hi : i < (sortDesc ps).length) :
    ((sortDesc ps).take i).sum + 2 * (sortDesc ps)[i] ≤ reqCap ps + 2 := by
  simpa [reqCap] using reqCapAux_ge_term (sortDesc ps) 0 0 i hi

lemma mem_genKAux (leaves : List ℕ) : ∀ (steps idx rem : ℕ) (ks : List ℕ),
    0 < steps → ks.length = steps → ks.sum = rem →
    (∀ j, j < steps → leaves.contains (idx + j) = true → 1 ≤ ks[j]!) →
    ks ∈ genKAux leaves steps idx rem
  | 0, _, _, _, hpos, _, _, _ => by omega
  | 1, idx, rem, ks, _, hlen, hsum, hleaf => by
    rcases ks with _ | ⟨v, _ | ⟨_, _⟩⟩
    · simp at hlen
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      subst hsum
      simp only [genKAux, List.contains_eq_mem]
      by_cases hc : idx ∈ leaves
      · have hv : 1 ≤ v := by
          have := hleaf 0 (by omega) (by simpa [List.contains_eq_mem] using hc)
          simpa using this
        simp [hc, hv]
      · simp [hc]
    · simp at hlen
  | steps + 2, idx, rem, ks, _, hlen, hsum, hleaf => by
    rcases ks with _ | ⟨v, rest⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.sum_cons] at hsum
      simp only [genKAux, List.mem_flatMap, List.mem_map, List.mem_range'_1]
      refine ⟨v, ⟨?_, ?_⟩, rest, ?_, rfl⟩
      · have hv : leaves.contains idx = true → 1 ≤ v := fun hc => by
          have := hleaf 0 (by omega) (by simpa using hc)
          simpa using this
        split_ifs with hc
        · exact hv hc
        · omega
      · have hv : leaves.contains idx = true → 1 ≤ v := fun hc => by
          have := hleaf 0 (by omega) (by simpa using hc)
          simpa using this
        split_ifs with hc
        · have := hv hc; omega
        · omega
      · apply mem_genKAux leaves (steps + 1) (idx + 1) (rem - v) rest (by omega) hlen (by omega)
        intro j hj hcj
        have h := hleaf (j + 1) (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hcj)
        simpa using h

lemma mem_genK (m : ℕ) (leaves : List ℕ) (ks : List ℕ)
    (hm : 0 < m) (hlen : ks.length = m) (hsum : ks.sum = 5)
    (hleaf : ∀ j, j < m → leaves.contains j = true → 1 ≤ ks[j]!) :
    ks ∈ genK m leaves :=
  mem_genKAux leaves m 0 5 ks hm hlen hsum (by simpa using hleaf)

/- Section 3: Tournament degree bounds and bimodal refutations -/

lemma outdeg_add_indeg {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (v : V) :
    #{u | G.Adj v u} + #{u | G.Adj u v} + 1 = Fintype.card V := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun u => G.Adj v u)
      (Finset.univ.filter fun u => G.Adj u v) := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    have hne : v ≠ u := fun h => hG.1 v (h ▸ h1)
    exact ((hG.2 v u hne).mp h1) h2
  have hunion : (Finset.univ.filter fun u => G.Adj v u) ∪ (Finset.univ.filter fun u => G.Adj u v) =
      Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (h | h)
      · exact ⟨fun h' => hG.1 v (h' ▸ h), trivial⟩
      · exact ⟨fun h' => hG.1 v (h' ▸ h), trivial⟩
    · rintro ⟨hne, _⟩
      by_cases h : G.Adj v u
      · exact Or.inl h
      · exact Or.inr (by_contra fun h' => h ((hG.2 v u (Ne.symm hne)).mpr h'))
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

lemma two_mul_sum_outdeg {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) :
    2 * ∑ v : V, #{u | G.Adj v u} = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hswap : ∑ v : V, #{u | G.Adj v u} = ∑ v : V, #{u | G.Adj u v} := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum : ∑ v : V, (#{u | G.Adj v u} + #{u | G.Adj u v}) =
      ∑ _v : V, (Fintype.card V - 1) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have := outdeg_add_indeg hG v
    omega
  rw [Finset.sum_add_distrib, ← hswap, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

lemma two_mul_sum_outdeg_subset {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (A : Finset V) :
    2 * ∑ v ∈ A, #{u ∈ A | G.Adj v u} = A.card * (A.card - 1) := by
  classical
  let GA : Digraph A := ⟨fun u v => G.Adj u.1 v.1⟩
  have hGA : GA.IsTournament := isTournament_induce hG A
  have h := two_mul_sum_outdeg hGA
  rw [Fintype.card_coe] at h
  have heq : ∑ v : A, #{u : A | GA.Adj v u} = ∑ v ∈ A, #{u ∈ A | G.Adj v u} := by
    rw [← Finset.sum_attach A (fun v => #{u ∈ A | G.Adj v u})]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.card_bij (fun (u : A) _ => u.1) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨u.2, hu⟩
    · intro u1 _ u2 _ h'; exact Subtype.ext h'
    · intro u hu; simp only [Finset.mem_filter] at hu
      exact ⟨⟨u, hu.1⟩, by simpa using hu.2, rfl⟩
  linarith

lemma outdeg_ge_two {n : ℕ} (hn : 10 ≤ n) {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (h2S : ∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
      (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u)
    (v : V) : 2 ≤ #{u | G.Adj v u} := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Finset V := Finset.univ.filter fun u => G.Adj v u
  let V1 : Finset V := (insert v S)ᶜ
  have hS : S.card ≤ 1 := by change #{u | G.Adj v u} ≤ 1; omega
  have hdisj : Disjoint S V1 := by
    rw [Finset.disjoint_left]
    intro u hu hV1
    simp [V1] at hV1
    exact hV1.2 hu
  have hV1ne : V1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc := Finset.card_compl (insert v S)
    rw [show (insert v S)ᶜ = V1 from rfl, he, Finset.card_empty, hV] at hc
    have hle : (insert v S).card ≤ S.card + 1 := Finset.card_insert_le v S
    omega
  have hne : S ∪ V1 ≠ Finset.univ := by
    intro hu
    have hv : v ∈ S ∪ V1 := hu ▸ Finset.mem_univ v
    simp only [Finset.mem_union, V1, Finset.mem_compl, Finset.mem_insert, true_or, not_true_eq_false,
      or_false, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hG.1 v hv
  obtain ⟨u, huV1, w, hwS, hwV1, hwu⟩ := h2S S hS V1 hdisj hV1ne hne
  have hweq : w = v := by
    by_contra hne'
    apply hwV1
    simp [V1, hne', hwS]
  subst hweq
  have huS : u ∈ S := by simp [S, hwu]
  simp [V1] at huV1
  exact huV1.2 huS

lemma outdeg_le {n : ℕ} (hn : 10 ≤ n) {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (h2S : ∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
      (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u)
    (v : V) : #{u | G.Adj v u} ≤ 2 * n - 5 := by
  classical
  have hsum := outdeg_add_indeg hG v
  suffices hin : 2 ≤ #{u | G.Adj u v} by omega
  by_contra hlt
  push Not at hlt
  let S : Finset V := Finset.univ.filter fun u => G.Adj u v
  let V1 : Finset V := {v}
  have hS : S.card ≤ 1 := by change #{u | G.Adj u v} ≤ 1; omega
  have hdisj : Disjoint S V1 := by
    rw [Finset.disjoint_singleton_right]
    simp [S, hG.1 v]
  have hne : S ∪ V1 ≠ Finset.univ := by
    intro hu
    have hc : (S ∪ V1).card ≤ S.card + V1.card := Finset.card_union_le S V1
    rw [hu, Finset.card_univ, hV] at hc
    simp [V1] at hc
    omega
  obtain ⟨u, huV1, w, hwS, hwV1, hwu⟩ := h2S S hS V1 hdisj (Finset.singleton_nonempty v) hne
  simp [V1] at huV1
  subst huV1
  exact hwS (by simp [S, hwu])

lemma exists_low_outdeg {n : ℕ} (hn : 10 ≤ n) {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ y : V, #{u | G.Adj y u} ≤ n - 2 := by
  classical
  by_contra hall
  push Not at hall
  have hsum := two_mul_sum_outdeg hG
  have hlb : ∑ _v : V, (n - 1) ≤ ∑ v : V, #{u | G.Adj v u} :=
    Finset.sum_le_sum fun v _ => by have := hall v; omega
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hV] at hlb
  rw [hV] at hsum
  have hsub : 2 * n - 2 - 1 = 2 * n - 3 := by omega
  rw [hsub] at hsum
  zify [show 2 ≤ 2 * n by omega, show 3 ≤ 2 * n by omega, show 1 ≤ n by omega] at hsum hlb
  nlinarith

lemma no_bimodal_6_15 {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 18) (hG : G.IsTournament)
    (h2S : ∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
      (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u)
    (hbi : ∀ v : V, #{u | G.Adj v u} = 6 ∨ #{u | G.Adj v u} = 15) : False := by
  classical
  let A : Finset V := Finset.univ.filter fun v => #{u | G.Adj v u} = 6
  have hsum := two_mul_sum_outdeg hG
  rw [hV] at hsum
  have hsplit : ∑ v : V, #{u | G.Adj v u} = ∑ v ∈ A, #{u | G.Adj v u} + ∑ v ∈ Aᶜ, #{u | G.Adj v u} := by
    rw [Finset.sum_add_sum_compl]
  have hA : ∑ v ∈ A, #{u | G.Adj v u} = 6 * A.card := by
    rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2]
    simp only [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hAc : ∑ v ∈ Aᶜ, #{u | G.Adj v u} = 15 * Aᶜ.card := by
    have h15 : ∀ v ∈ Aᶜ, #{u | G.Adj v u} = 15 := by
      intro v hv
      simp [A] at hv
      rcases hbi v with h6 | h15
      · exact absurd h6 hv
      · exact h15
    rw [Finset.sum_congr rfl h15]
    simp [mul_comm]
  have hcc : A.card + Aᶜ.card = 18 := by
    rw [Finset.card_add_card_compl, hV]
  have hAcard : A.card = 13 := by omega
  have hAccard : Aᶜ.card = 5 := by omega
  have hsub := two_mul_sum_outdeg_subset hG A
  rw [hAcard] at hsub
  have hsub_eq : ∑ v ∈ A, #{u ∈ A | G.Adj v u} = ∑ v ∈ A, #{u | G.Adj v u} := by omega
  have hle : ∀ v ∈ A, #{u ∈ A | G.Adj v u} ≤ #{u | G.Adj v u} := fun v _ =>
    Finset.card_le_card fun u hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
  have heq_each : ∀ v ∈ A, #{u ∈ A | G.Adj v u} = #{u | G.Adj v u} := by
    intro v hv
    by_contra hne
    have hlt : #{u ∈ A | G.Adj v u} < #{u | G.Adj v u} := lt_of_le_of_ne (hle v hv) hne
    have hlt_sum : ∑ w ∈ A, #{u ∈ A | G.Adj w u} < ∑ w ∈ A, #{u | G.Adj w u} :=
      Finset.sum_lt_sum hle ⟨v, hv, hlt⟩
    omega
  have hAc_ne : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hAc_univ : (∅ ∪ Aᶜ) ≠ Finset.univ := by
    intro hu
    have := congrArg Finset.card hu
    simp [Finset.card_univ, hV, hAccard] at this
  obtain ⟨u, huAc, v, _, hvAc, hvu⟩ := h2S ∅ (by simp) Aᶜ (Finset.disjoint_empty_left _) hAc_ne hAc_univ
  have hvA : v ∈ A := by simpa using hvAc
  have heqv := heq_each v hvA
  have hss : A.filter (fun w => G.Adj v w) ⊆ Finset.univ.filter (fun w => G.Adj v w) :=
    fun w hw => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
  have heqs : A.filter (fun w => G.Adj v w) = Finset.univ.filter (fun w => G.Adj v w) :=
    Finset.eq_of_subset_of_card_le hss (by omega)
  have huA : u ∈ A.filter (fun w => G.Adj v w) := by
    rw [heqs]; simp [hvu]
  exact (Finset.mem_compl.mp huAc) (Finset.mem_filter.mp huA).1

lemma no_bimodal_2_13 {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 20) (hG : G.IsTournament)
    (hbi : ∀ v : V, #{u | G.Adj v u} = 2 ∨ #{u | G.Adj v u} = 13) : False := by
  classical
  let A : Finset V := Finset.univ.filter fun v => #{u | G.Adj v u} = 2
  have hsum := two_mul_sum_outdeg hG
  rw [hV] at hsum
  have hsplit : ∑ v : V, #{u | G.Adj v u} = ∑ v ∈ A, #{u | G.Adj v u} + ∑ v ∈ Aᶜ, #{u | G.Adj v u} := by
    rw [Finset.sum_add_sum_compl]
  have hA : ∑ v ∈ A, #{u | G.Adj v u} = 2 * A.card := by
    rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2]
    simp only [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hAc : ∑ v ∈ Aᶜ, #{u | G.Adj v u} = 13 * Aᶜ.card := by
    have h13 : ∀ v ∈ Aᶜ, #{u | G.Adj v u} = 13 := by
      intro v hv; simp [A] at hv; rcases hbi v with h | h; exact absurd h hv; exact h
    rw [Finset.sum_congr rfl h13]; simp [mul_comm]
  have hcc : A.card + Aᶜ.card = 20 := by rw [Finset.card_add_card_compl, hV]
  omega

lemma no_bimodal_6_17 {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 20) (hG : G.IsTournament)
    (hbi : ∀ v : V, #{u | G.Adj v u} = 6 ∨ #{u | G.Adj v u} = 17) : False := by
  classical
  let A : Finset V := Finset.univ.filter fun v => #{u | G.Adj v u} = 6
  have hsum := two_mul_sum_outdeg hG
  rw [hV] at hsum
  have hsplit : ∑ v : V, #{u | G.Adj v u} = ∑ v ∈ A, #{u | G.Adj v u} + ∑ v ∈ Aᶜ, #{u | G.Adj v u} := by
    rw [Finset.sum_add_sum_compl]
  have hA : ∑ v ∈ A, #{u | G.Adj v u} = 6 * A.card := by
    rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2]
    simp only [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hAc : ∑ v ∈ Aᶜ, #{u | G.Adj v u} = 17 * Aᶜ.card := by
    have h17 : ∀ v ∈ Aᶜ, #{u | G.Adj v u} = 17 := by
      intro v hv; simp [A] at hv; rcases hbi v with h | h; exact absurd h hv; exact h
    rw [Finset.sum_congr rfl h17]; simp [mul_comm]
  have hcc : A.card + Aᶜ.card = 20 := by rw [Finset.card_add_card_compl, hV]
  omega

/- Section 4: Tree classification on 5 and 6 vertices -/

def edgesAdj (edges : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  (a, b) ∈ edges ∨ (b, a) ∈ edges

instance (edges : List (ℕ × ℕ)) (a b : ℕ) : Decidable (edgesAdj edges a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ edges ∨ (b, a) ∈ edges))

lemma adj_iff_of_edges_injective {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (edges : List (ℕ × ℕ)) (hlen : edges.length = m - 1)
    (hnodup : (edges.map fun p => s(p.1, p.2)).Nodup)
    (hbound : ∀ p ∈ edges, p.1 < m ∧ p.2 < m)
    (e : Fin m ≃ Fin m)
    (hsub : ∀ p ∈ edges, ∃ h1 : p.1 < m, ∃ h2 : p.2 < m,
      T.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩)) :
    ∀ a b : Fin m, T.Adj (e a) (e b) ↔ edgesAdj edges a.1 b.1 := by
  classical
  let E0 : Finset (Sym2 (Fin m)) :=
    edges.attach.toFinset.image fun ⟨p, hp⟩ =>
      s(e ⟨p.1, (hbound p hp).1⟩, e ⟨p.2, (hbound p hp).2⟩)
  have hE0_sub : E0 ⊆ T.edgeFinset := by
    intro s hs
    simp only [E0, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and, Subtype.exists] at hs
    rcases hs with ⟨p, hp, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    obtain ⟨h1, h2, hadj⟩ := hsub p hp
    exact hadj
  have hE0_card : E0.card = m - 1 := by
    have hinj : Function.Injective (fun x : {p // p ∈ edges} =>
        s(e ⟨x.1.1, (hbound x.1 x.2).1⟩, e ⟨x.1.2, (hbound x.1 x.2).2⟩)) := by
      intro ⟨p, hp⟩ ⟨q, hq⟩ hEq
      have hEq' : s(p.1, p.2) = s(q.1, q.2) := by
        rw [Sym2.eq_iff] at hEq ⊢
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Fin.val (e.injective h1), congrArg Fin.val (e.injective h2)⟩
        · exact Or.inr ⟨congrArg Fin.val (e.injective h1), congrArg Fin.val (e.injective h2)⟩
      by_contra hne
      have hpq : p ≠ q := fun h => hne (Subtype.ext h)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hij : i ≠ j := fun h => hpq (by subst h; rfl)
      have hnd := List.pairwise_iff_getElem.mp hnodup
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · exact hnd i j (by simpa using hi) (by simpa using hj) hlt (by simpa using hEq')
      · exact hnd j i (by simpa using hj) (by simpa using hi) hgt (by simpa using hEq'.symm)
    rw [Finset.card_image_of_injective _ hinj]
    have hnd_e : edges.Nodup := List.Nodup.of_map _ hnodup
    have hnd_a : edges.attach.Nodup := List.nodup_attach.mpr hnd_e
    rw [List.toFinset_card_of_nodup hnd_a, List.length_attach, hlen]
  have hT_card : T.edgeFinset.card = m - 1 := by
    have h := hT.card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  have hE0_eq : E0 = T.edgeFinset := Finset.eq_of_subset_of_card_le hE0_sub (by omega)
  intro a b
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, ← hE0_eq]
  simp only [E0, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and, Subtype.exists,
    Sym2.eq_iff, edgesAdj]
  constructor
  · rintro ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      have h1' : p.1 = a.1 := congrArg Fin.val (e.injective h1)
      have h2' : p.2 = b.1 := congrArg Fin.val (e.injective h2)
      rcases p with ⟨p1, p2⟩; simp at h1' h2'; subst h1' h2'; exact hp
    · right
      have h1' : p.1 = b.1 := congrArg Fin.val (e.injective h1)
      have h2' : p.2 = a.1 := congrArg Fin.val (e.injective h2)
      rcases p with ⟨p1, p2⟩; simp at h1' h2'; subst h1' h2'; exact hp
  · rintro (h | h)
    · exact ⟨(a.1, b.1), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(b.1, a.1), h, Or.inr ⟨rfl, rfl⟩⟩

lemma tree_sum_deg {m : ℕ} {T : SimpleGraph (Fin m)} [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v : Fin m, T.degree v = 2 * (m - 1) := by
  classical
  have h1 := T.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h2
  omega

lemma tree_deg_pos {m : ℕ} (hm : 2 ≤ m) {T : SimpleGraph (Fin m)} [DecidableRel T.Adj] (hT : T.IsTree) (v : Fin m) :
    1 ≤ T.degree v := by
  classical
  have hex : ∃ w : Fin m, w ≠ v := by
    by_cases hv : v.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨w, hw⟩ := hex
  obtain ⟨p⟩ := hT.connected.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hadj⟩

lemma equiv_of_list_fin {m : ℕ} (vs : List (Fin m)) (hlen : vs.length = m) (hnd : vs.Nodup) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin m, e i = vs[i.1]'(by omega) := by
  let f : Fin m → Fin m := fun i => vs[i.1]'(by omega)
  have hinj : Function.Injective f := by
    intro i j hij
    have hnd' := List.nodup_iff_injective_getElem.mp hnd
    have hEq := hnd' (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun _ => rfl⟩

lemma nodup_of_univ_fin {m : ℕ} (l : List (Fin m)) (hlen : l.length = m)
    (hcov : ∀ z : Fin m, z ∈ l) : l.Nodup := by
  classical
  have hu : l.toFinset = Finset.univ := by ext z; simp [hcov z]
  have hc : l.dedup.length = l.length := by
    rw [← List.card_toFinset, hu, Finset.card_univ, Fintype.card_fin, hlen]
  have hsub : l.dedup.Sublist l := List.dedup_sublist l
  have heq : l.dedup = l := hsub.eq_of_length hc
  exact List.dedup_eq_self.mp heq

lemma walk_exists_crossing_edge {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ u v, u ∉ S ∧ v ∈ S ∧ G.Adj u v := by
  induction p with
  | nil => exact absurd hb ha
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · exact ⟨x, y, ha, hy, hxy⟩
    · exact ih hy hb

lemma path_internal_two_nbrs {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) {u : V} (hu : u ∈ p.support) (hua : u ≠ a) (hub : u ≠ b) :
    ∃ x y, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ G.Adj u x ∧ G.Adj u y := by
  induction p with
  | nil => simp at hu; exact absurd hu hua
  | @cons v w z hvw q ih =>
    have hq : q.IsPath := hp.of_cons
    have hv_not : v ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | huq
    · exact absurd rfl hua
    · by_cases huw : u = w
      · cases q with
        | nil => exact absurd huw hub
        | @cons _ w2 _ hww2 q' =>
          have hw2_mem : w2 ∈ (SimpleGraph.Walk.cons hww2 q').support := by simp
          have hne : v ≠ w2 := fun h => hv_not (h ▸ hw2_mem)
          refine ⟨v, w2, hne, List.mem_cons_self,
            List.mem_cons_of_mem _ hw2_mem,
            huw ▸ hvw.symm, huw ▸ hww2⟩
      · obtain ⟨x, y, hxy, hx, hy, hux, huy⟩ := ih hq huq huw hub
        exact ⟨x, y, hxy, by simp [hx], by simp [hy], hux, huy⟩

lemma tree_is_path_of_max_deg_le_two {m : ℕ} (hm : 2 ≤ m) {T : SimpleGraph (Fin m)} [DecidableRel T.Adj]
    (hT : T.IsTree) (hmax : ∀ v : Fin m, T.degree v ≤ 2) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin m, (hi : i.1 + 1 < m) →
      T.Adj (e i) (e ⟨i.1 + 1, hi⟩) := by
  classical
  have hsum := tree_sum_deg hT
  have hpos : ∀ v : Fin m, 1 ≤ T.degree v := tree_deg_pos hm hT
  let L1 : Finset (Fin m) := Finset.univ.filter fun v => T.degree v = 1
  have hL1_card : L1.card = 2 := by
    have hdiff : ∑ v : Fin m, (2 - T.degree v) = 2 := by
      have hadd : ∑ v : Fin m, (2 - T.degree v) + ∑ v : Fin m, T.degree v = ∑ _v : Fin m, 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have := hmax v; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      omega
    have hsplit : ∑ v : Fin m, (2 - T.degree v) = L1.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 := hpos v; have h2 := hmax v
      by_cases hv : T.degree v = 1
      · simp [hv]
      · simp [hv]; omega
    omega
  obtain ⟨a, b, hab, hL1eq⟩ := Finset.card_eq_two.mp hL1_card
  have haL1 : a ∈ L1 := by rw [hL1eq]; simp
  have hbL1 : b ∈ L1 := by rw [hL1eq]; simp
  have ha1 : T.degree a = 1 := (Finset.mem_filter.mp haL1).2
  have hb1 : T.degree b = 1 := (Finset.mem_filter.mp hbL1).2
  let p := (hT.connected.preconnected a b).some.toPath
  have hcover : ∀ x : Fin m, x ∈ p.1.support := by
    intro x
    by_contra hx
    obtain ⟨q⟩ := hT.connected.preconnected x a
    obtain ⟨v, u, hv, hu, hvu⟩ := walk_exists_crossing_edge (S := {z | z ∈ p.1.support}) q hx
      (SimpleGraph.Walk.start_mem_support p.1)
    have huv : T.Adj u v := hvu.symm
    by_cases hua : u = a
    · subst hua
      rcases p with ⟨pw, hpw⟩
      cases pw with
      | nil => exact hab rfl
      | @cons _ w _ haw q' =>
        have hw_mem : w ∈ (SimpleGraph.Walk.cons haw q').support := by simp
        have hvw : v ≠ w := fun h => hv (h ▸ hw_mem)
        have h2 : ({v, w} : Finset (Fin m)) ⊆ T.neighborFinset u := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact (T.mem_neighborFinset u _).mpr (by assumption)
        have hc := Finset.card_le_card h2
        rw [Finset.card_pair hvw] at hc
        change 2 ≤ T.degree u at hc
        omega
    · by_cases hub : u = b
      · subst hub
        let pr := p.1.reverse
        have hpr_supp : ∀ z, z ∈ pr.support ↔ z ∈ p.1.support := fun z => by simp [pr]
        cases hpr : pr with
        | nil =>
          exact absurd rfl hab.symm
        | @cons _ w _ hbw q' =>
          have hw_mem : w ∈ p.1.support := (hpr_supp w).mp (by rw [hpr]; simp)
          have hvw : v ≠ w := fun h => hv (h ▸ hw_mem)
          have h2 : ({v, w} : Finset (Fin m)) ⊆ T.neighborFinset u := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact (T.mem_neighborFinset u _).mpr (by assumption)
          have hc := Finset.card_le_card h2
          rw [Finset.card_pair hvw] at hc
          change 2 ≤ T.degree u at hc
          omega
      · obtain ⟨x1, x2, hx12, hx1, hx2, hux1, hux2⟩ := path_internal_two_nbrs p.1 p.2 hu hua hub
        have hvx1 : v ≠ x1 := fun h => hv (h ▸ hx1)
        have hvx2 : v ≠ x2 := fun h => hv (h ▸ hx2)
        have h3 : ({v, x1, x2} : Finset (Fin m)) ⊆ T.neighborFinset u := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact (T.mem_neighborFinset u _).mpr (by assumption)
        have hc := Finset.card_le_card h3
        rw [Finset.card_insert_of_notMem (by simp [hvx1, hvx2]), Finset.card_pair hx12] at hc
        change 3 ≤ T.degree u at hc
        have := hmax u
        omega
  have hnd : p.1.support.Nodup := p.2.support_nodup
  have hlen : p.1.support.length = m := by
    have hto : p.1.support.toFinset = Finset.univ := by
      ext x; simp [hcover x]
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_univ, Fintype.card_fin]
  obtain ⟨e, he⟩ := equiv_of_list_fin p.1.support hlen hnd
  refine ⟨e, fun i hi => ?_⟩
  rw [he i, he ⟨i.1 + 1, hi⟩]
  have hlen' : i.1 < p.1.length := by
    have := SimpleGraph.Walk.length_support p.1; omega
  have hget := p.1.adj_getVert_succ hlen'
  have h1 : p.1.getVert i.1 = p.1.support[i.1]'(by omega) :=
    SimpleGraph.Walk.getVert_eq_support_getElem p.1 (by omega)
  have h2 : p.1.getVert (i.1 + 1) = p.1.support[i.1 + 1]'(by omega) :=
    SimpleGraph.Walk.getVert_eq_support_getElem p.1 (by omega)
  rw [← h1, ← h2]
  exact hget

lemma classify_tree_5 {T : SimpleGraph (Fin 5)} (hT : T.IsTree) :
    (∃ e : Fin 5 ≃ Fin 5, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(0,2),(0,3),(0,4)] a.1 b.1) ∨
    (∃ e : Fin 5 ≃ Fin 5, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(1,2),(2,3),(2,4)] a.1 b.1) ∨
    (∃ e : Fin 5 ≃ Fin 5, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(1,2),(2,3),(3,4)] a.1 b.1) := by
  classical
  have hsum := tree_sum_deg hT
  have hpos : ∀ v : Fin 5, 1 ≤ T.degree v := tree_deg_pos (by omega) hT
  have hle4 : ∀ v : Fin 5, T.degree v ≤ 4 := fun v => by
    have := T.degree_lt_card_verts v; rw [Fintype.card_fin] at this; omega
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun v => T.degree v) Finset.univ_nonempty
  have hrmax : ∀ v : Fin 5, T.degree v ≤ T.degree r := fun v => hr v (Finset.mem_univ v)
  have hr2 : 2 ≤ T.degree r := by
    by_contra hlt
    have : ∑ v : Fin 5, T.degree v ≤ ∑ _v : Fin 5, 1 := Finset.sum_le_sum fun v _ => by have := hrmax v; omega
    simp at this; omega
  have hr4 : T.degree r ≤ 4 := hle4 r
  interval_cases hdeg : T.degree r
  · right; right
    obtain ⟨e, he⟩ := tree_is_path_of_max_deg_le_two (by omega) hT (fun v => hdeg ▸ hrmax v)
    refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(1,2),(2,3),(3,4)] rfl (by decide) (by decide) e ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, he ⟨0, by decide⟩ (by decide)⟩
    · exact ⟨by decide, by decide, he ⟨1, by decide⟩ (by decide)⟩
    · exact ⟨by decide, by decide, he ⟨2, by decide⟩ (by decide)⟩
    · exact ⟨by decide, by decide, he ⟨3, by decide⟩ (by decide)⟩
  · right; left
    have hnc : (T.neighborFinset r).card = 3 := hdeg
    obtain ⟨a, b, c, hab, hac, hbc, hneq⟩ := Finset.card_eq_three.mp hnc
    have hra : T.Adj r a := (T.mem_neighborFinset r a).mp (hneq ▸ by simp)
    have hrb : T.Adj r b := (T.mem_neighborFinset r b).mp (hneq ▸ by simp)
    have hrc : T.Adj r c := (T.mem_neighborFinset r c).mp (hneq ▸ by simp)
    have hS_card : ({r, a, b, c} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbc]
      · simp [hab, hac]
      · simp [T.ne_of_adj hra, T.ne_of_adj hrb, T.ne_of_adj hrc]
    have hcomp_card : (Finset.univ \ ({r, a, b, c} : Finset (Fin 5))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS_card]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({r, a, b, c} : Finset (Fin 5))).card)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨hxr, hxa, hxb, hxc⟩
    obtain ⟨y, hxy⟩ := Finset.card_pos.mp (show 0 < (T.neighborFinset x).card by
      have := hpos x; rw [← T.card_neighborFinset_eq_degree] at this; omega)
    rw [T.mem_neighborFinset] at hxy
    have hyr : y ≠ r := by
      intro h
      have : x ∈ T.neighborFinset r := (T.mem_neighborFinset r x).mpr (h ▸ hxy.symm)
      rw [hneq] at this; simp [hxa, hxb, hxc] at this
    have h5 : ∀ z : Fin 5, z = r ∨ z = a ∨ z = b ∨ z = c ∨ z = x := by
      intro z
      by_contra hz; push Not at hz
      have hsub : insert x ({r, a, b, c} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      have h5c : (insert x ({r, a, b, c} : Finset (Fin 5))).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hxr, hxa, hxb, hxc]), hS_card]
      have heq := Finset.eq_of_subset_of_card_le hsub (by simp [h5c])
      have : z ∈ insert x ({r, a, b, c} : Finset (Fin 5)) := heq ▸ Finset.mem_univ z
      simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2] at this
    have hy_in : y = a ∨ y = b ∨ y = c := by
      rcases h5 y with hy_r | hy_a | hy_b | hy_c | hy_x
      · exact absurd hy_r hyr
      · exact Or.inl hy_a
      · exact Or.inr (Or.inl hy_b)
      · exact Or.inr (Or.inr hy_c)
      · exact absurd (hy_x ▸ hxy) (T.loopless.irrefl x)
    have mkFork : ∀ u v w : Fin 5, T.Adj x u → T.Adj r u → T.Adj r v → T.Adj r w →
        (∀ z : Fin 5, z ∈ [x, u, r, v, w]) →
        ∃ e : Fin 5 ≃ Fin 5, ∀ i j, T.Adj (e i) (e j) ↔ edgesAdj [(0,1),(1,2),(2,3),(2,4)] i.1 j.1 := by
      intro u v w hxu hru hrv hrw hcov
      obtain ⟨e, he⟩ := equiv_of_list_fin [x, u, r, v, w] rfl (nodup_of_univ_fin _ rfl hcov)
      refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(1,2),(2,3),(2,4)] rfl (by decide) (by decide) e ?_⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, by simpa [he] using hxu⟩
      · exact ⟨by decide, by decide, by simpa [he] using hru.symm⟩
      · exact ⟨by decide, by decide, by simpa [he] using hrv⟩
      · exact ⟨by decide, by decide, by simpa [he] using hrw⟩
    rcases hy_in with hya | hyb | hyc
    · exact mkFork a b c (hya ▸ hxy) hra hrb hrc (fun z => by rcases h5 z with rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact mkFork b a c (hyb ▸ hxy) hrb hra hrc (fun z => by rcases h5 z with rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact mkFork c a b (hyc ▸ hxy) hrc hra hrb (fun z => by rcases h5 z with rfl | rfl | rfl | rfl | rfl <;> simp)
  · left
    have hnc : (T.neighborFinset r).card = 4 := hdeg
    let ls := (T.neighborFinset r).toList
    have hls_len : ls.length = 4 := by rw [Finset.length_toList, hnc]
    have hls_nd : ls.Nodup := Finset.nodup_toList _
    have hr_not : r ∉ ls := by simp [ls, T.mem_neighborFinset]
    obtain ⟨e, he⟩ := equiv_of_list_fin (r :: ls) (by simp [hls_len]) (List.nodup_cons.mpr ⟨hr_not, hls_nd⟩)
    refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(0,2),(0,3),(0,4)] rfl (by decide) (by decide) e ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      refine ⟨by omega, by omega, ?_⟩ <;>
      (rw [he, he]; exact (T.mem_neighborFinset _ _).mp (Finset.mem_toList.mp (List.getElem_mem _)))

lemma classify_tree_6 {T : SimpleGraph (Fin 6)} (hT : T.IsTree) :
    (∃ e : Fin 6 ≃ Fin 6, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(0,2),(0,3),(0,4),(0,5)] a.1 b.1) ∨
    (∃ e : Fin 6 ≃ Fin 6, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(0,2),(0,3),(0,4),(4,5)] a.1 b.1) ∨
    (∃ e : Fin 6 ≃ Fin 6, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(0,2),(0,3),(3,4),(3,5)] a.1 b.1) ∨
    (∃ e : Fin 6 ≃ Fin 6, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(1,2),(2,3),(3,4),(3,5)] a.1 b.1) ∨
    (∃ e : Fin 6 ≃ Fin 6, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(1,2),(2,3),(3,4),(2,5)] a.1 b.1) ∨
    (∃ e : Fin 6 ≃ Fin 6, ∀ a b, T.Adj (e a) (e b) ↔ edgesAdj [(0,1),(1,2),(2,3),(3,4),(4,5)] a.1 b.1) := by
  classical
  have hsum := tree_sum_deg hT
  have hpos : ∀ v : Fin 6, 1 ≤ T.degree v := tree_deg_pos (by omega) hT
  have hle5 : ∀ v : Fin 6, T.degree v ≤ 5 := fun v => by
    have := T.degree_lt_card_verts v; rw [Fintype.card_fin] at this; omega
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun v => T.degree v) Finset.univ_nonempty
  have hrmax : ∀ v : Fin 6, T.degree v ≤ T.degree r := fun v => hr v (Finset.mem_univ v)
  have hr2 : 2 ≤ T.degree r := by
    by_contra hlt
    have : ∑ v : Fin 6, T.degree v ≤ ∑ _v : Fin 6, 1 := Finset.sum_le_sum fun v _ => by have := hrmax v; omega
    simp at this; omega
  have hr5 : T.degree r ≤ 5 := hle5 r
  interval_cases hdeg : T.degree r
  · right; right; right; right; right
    obtain ⟨e, he⟩ := tree_is_path_of_max_deg_le_two (by omega) hT (fun v => hdeg ▸ hrmax v)
    refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(1,2),(2,3),(3,4),(4,5)] rfl (by decide) (by decide) e ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, he ⟨0, by decide⟩ (by decide)⟩
    · exact ⟨by decide, by decide, he ⟨1, by decide⟩ (by decide)⟩
    · exact ⟨by decide, by decide, he ⟨2, by decide⟩ (by decide)⟩
    · exact ⟨by decide, by decide, he ⟨3, by decide⟩ (by decide)⟩
    · exact ⟨by decide, by decide, he ⟨4, by decide⟩ (by decide)⟩
  · have hnc : (T.neighborFinset r).card = 3 := hdeg
    obtain ⟨a, b, c, hab, hac, hbc, hneq⟩ := Finset.card_eq_three.mp hnc
    have hra : T.Adj r a := (T.mem_neighborFinset r a).mp (hneq ▸ by simp)
    have hrb : T.Adj r b := (T.mem_neighborFinset r b).mp (hneq ▸ by simp)
    have hrc : T.Adj r c := (T.mem_neighborFinset r c).mp (hneq ▸ by simp)
    let S4 : Finset (Fin 6) := {r, a, b, c}
    have hS4_card : S4.card = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbc]
      · simp [hab, hac]
      · simp [T.ne_of_adj hra, T.ne_of_adj hrb, T.ne_of_adj hrc]
    have hcomp_card : (Finset.univ \ S4).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS4_card]
    obtain ⟨x, y, hxy_ne, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
    have hx_not : x ∉ S4 := (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ (by simp : x ∈ ({x, y} : Finset (Fin 6))))).2
    have hy_not : y ∉ S4 := (Finset.mem_sdiff.mp (hcomp_eq.symm ▸ (by simp : y ∈ ({x, y} : Finset (Fin 6))))).2
    have hnot_r : ∀ z ∉ S4, ¬ T.Adj r z := by
      intro z hz hadj
      have : z ∈ T.neighborFinset r := (T.mem_neighborFinset r z).mpr hadj
      rw [hneq] at this
      exact hz (by simp only [S4, Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)
    obtain ⟨q⟩ := hT.connected.preconnected x r
    obtain ⟨u0, v0, hu0, hv0, huv0⟩ := walk_exists_crossing_edge q hx_not (by simp [S4])
    have hu0_xy : u0 = x ∨ u0 = y := by
      have : u0 ∈ Finset.univ \ S4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu0⟩
      rw [hcomp_eq] at this; simp at this; exact this
    have hv0_abc : v0 = a ∨ v0 = b ∨ v0 = c := by
      have hv0' : v0 ∈ S4 := hv0
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv0'
      rcases hv0' with hvr | h
      · exact absurd (hvr ▸ huv0.symm) (hnot_r u0 hu0)
      · exact h
    have classifyFrom : ∀ p1 p2 w1 w2 w3 : Fin 6,
        T.Adj r w1 → T.Adj r w2 → T.Adj r w3 → T.Adj p1 w1 →
        (∀ z : Fin 6, z = r ∨ z = w1 ∨ z = w2 ∨ z = w3 ∨ z = p1 ∨ z = p2) →
        ¬ T.Adj r p2 →
        (∃ e : Fin 6 ≃ Fin 6, ∀ i j, T.Adj (e i) (e j) ↔ edgesAdj [(0,1),(0,2),(0,3),(3,4),(3,5)] i.1 j.1) ∨
        (∃ e : Fin 6 ≃ Fin 6, ∀ i j, T.Adj (e i) (e j) ↔ edgesAdj [(0,1),(1,2),(2,3),(3,4),(3,5)] i.1 j.1) ∨
        (∃ e : Fin 6 ≃ Fin 6, ∀ i j, T.Adj (e i) (e j) ↔ edgesAdj [(0,1),(1,2),(2,3),(3,4),(2,5)] i.1 j.1) := by
      intro p1 p2 w1 w2 w3 hr1 hr2' hr3 hp1w1 hall hnr2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (T.neighborFinset p2).card by
        have := hpos p2; rw [← T.card_neighborFinset_eq_degree] at this; omega)
      rw [T.mem_neighborFinset] at hz
      rcases hall z with hzr | hzw1 | hzw2 | hzw3 | hzp1 | hzp2
      · exact absurd (hzr ▸ hz.symm) hnr2
      · left
        obtain ⟨e, he⟩ := equiv_of_list_fin [r, w2, w3, w1, p1, p2] rfl
          (nodup_of_univ_fin _ rfl fun q => by rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(0,2),(0,3),(3,4),(3,5)] rfl (by decide) (by decide) e ?_⟩
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, by simpa [he] using hr2'⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr3⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr1⟩
        · exact ⟨by decide, by decide, by simpa [he] using hp1w1.symm⟩
        · exact ⟨by decide, by decide, by simpa [he] using (hzw1 ▸ hz).symm⟩
      · right; right
        obtain ⟨e, he⟩ := equiv_of_list_fin [p1, w1, r, w2, p2, w3] rfl
          (nodup_of_univ_fin _ rfl fun q => by rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(1,2),(2,3),(3,4),(2,5)] rfl (by decide) (by decide) e ?_⟩
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, by simpa [he] using hp1w1⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr1.symm⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr2'⟩
        · exact ⟨by decide, by decide, by simpa [he] using (hzw2 ▸ hz).symm⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr3⟩
      · right; right
        obtain ⟨e, he⟩ := equiv_of_list_fin [p1, w1, r, w3, p2, w2] rfl
          (nodup_of_univ_fin _ rfl fun q => by rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(1,2),(2,3),(3,4),(2,5)] rfl (by decide) (by decide) e ?_⟩
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, by simpa [he] using hp1w1⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr1.symm⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr3⟩
        · exact ⟨by decide, by decide, by simpa [he] using (hzw3 ▸ hz).symm⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr2'⟩
      · right; left
        obtain ⟨e, he⟩ := equiv_of_list_fin [p2, p1, w1, r, w2, w3] rfl
          (nodup_of_univ_fin _ rfl fun q => by rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(1,2),(2,3),(3,4),(3,5)] rfl (by decide) (by decide) e ?_⟩
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, by decide, by simpa [he] using (hzp1 ▸ hz)⟩
        · exact ⟨by decide, by decide, by simpa [he] using hp1w1⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr1.symm⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr2'⟩
        · exact ⟨by decide, by decide, by simpa [he] using hr3⟩
      · exact absurd (hzp2 ▸ hz) (T.loopless.irrefl p2)
    have hall6 : ∀ z : Fin 6, z = r ∨ z = a ∨ z = b ∨ z = c ∨ z = x ∨ z = y := by
      intro z
      by_cases hz : z ∈ S4
      · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp
      · have hmem : z ∈ Finset.univ \ S4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
        rw [hcomp_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> simp
    have wrap : ∀ P Q R : Prop, (P ∨ Q ∨ R) →
        (∃ e : Fin 6 ≃ Fin 6, ∀ i j, T.Adj (e i) (e j) ↔ edgesAdj [(0,1),(0,2),(0,3),(0,4),(0,5)] i.1 j.1) ∨
        (∃ e : Fin 6 ≃ Fin 6, ∀ i j, T.Adj (e i) (e j) ↔ edgesAdj [(0,1),(0,2),(0,3),(0,4),(4,5)] i.1 j.1) ∨
        P ∨ Q ∨ R ∨
        (∃ e : Fin 6 ≃ Fin 6, ∀ i j, T.Adj (e i) (e j) ↔ edgesAdj [(0,1),(1,2),(2,3),(3,4),(4,5)] i.1 j.1) := by
      intro P Q R h; right; right; rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    apply wrap
    rcases hu0_xy with hu0x | hu0y
    · rcases hv0_abc with hv0a | hv0b | hv0c
      · exact classifyFrom x y a b c hra hrb hrc (hu0x ▸ hv0a ▸ huv0) hall6 (hnot_r y hy_not)
      · exact classifyFrom x y b a c hrb hra hrc (hu0x ▸ hv0b ▸ huv0) (fun z => by rcases hall6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (hnot_r y hy_not)
      · exact classifyFrom x y c a b hrc hra hrb (hu0x ▸ hv0c ▸ huv0) (fun z => by rcases hall6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (hnot_r y hy_not)
    · rcases hv0_abc with hv0a | hv0b | hv0c
      · exact classifyFrom y x a b c hra hrb hrc (hu0y ▸ hv0a ▸ huv0) (fun z => by rcases hall6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (hnot_r x hx_not)
      · exact classifyFrom y x b a c hrb hra hrc (hu0y ▸ hv0b ▸ huv0) (fun z => by rcases hall6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (hnot_r x hx_not)
      · exact classifyFrom y x c a b hrc hra hrb (hu0y ▸ hv0c ▸ huv0) (fun z => by rcases hall6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (hnot_r x hx_not)
  · right; left
    have hnc : (T.neighborFinset r).card = 4 := hdeg
    have hr_not : r ∉ T.neighborFinset r := by simp [T.mem_neighborFinset]
    let S5 : Finset (Fin 6) := insert r (T.neighborFinset r)
    have hS5_card : S5.card = 5 := by rw [Finset.card_insert_of_notMem hr_not, hnc]
    have hcomp_card : (Finset.univ \ S5).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS5_card]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S5).card)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S5, Finset.mem_insert, not_or] at hx
    rcases hx with ⟨hxr, hxn⟩
    obtain ⟨u, hxu⟩ := Finset.card_pos.mp (show 0 < (T.neighborFinset x).card by
      have := hpos x; rw [← T.card_neighborFinset_eq_degree] at this; omega)
    rw [T.mem_neighborFinset] at hxu
    have hur : u ≠ r := fun h => hxn ((T.mem_neighborFinset r x).mpr (h ▸ hxu.symm))
    have hux : u ≠ x := (T.ne_of_adj hxu).symm
    have hu_in : u ∈ T.neighborFinset r := by
      by_contra hun
      have h6 : (insert x S5).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [S5, hxr, hxn]), hS5_card]
      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ (insert x S5)) (by simp [h6])
      have : u ∈ insert x S5 := heq ▸ Finset.mem_univ u
      simp [S5, hux, hur, hun] at this
    let rest := ((T.neighborFinset r).erase u).toList
    have hrest_len : rest.length = 3 := by
      rw [Finset.length_toList, Finset.card_erase_of_mem hu_in, hnc]
    have hrest_nd : rest.Nodup := Finset.nodup_toList _
    have hnd : (r :: (rest ++ [u, x])).Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hrest_nd, by simp [hux], ?_⟩
      · simp only [List.mem_append, rest, Finset.mem_toList, Finset.mem_erase, T.mem_neighborFinset,
          List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => T.loopless.irrefl r h.2, Ne.symm hur, Ne.symm hxr⟩
      · intro z hz w hw
        simp only [rest, Finset.mem_toList, Finset.mem_erase] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hz.1
        · intro h; subst h; exact hxn hz.2
    obtain ⟨e, he⟩ := equiv_of_list_fin (r :: (rest ++ [u, x])) (by simp [hrest_len]) hnd
    refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(0,2),(0,3),(0,4),(4,5)] rfl (by decide) (by decide) e ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by omega, by omega, ?_⟩
      rw [he, he]
      have hget : (r :: (rest ++ [u, x]))[1]'(by simp [hrest_len]) = rest[0]'(by omega) := by
        simp [List.getElem_append_left (by omega : 0 < rest.length)]
      rw [hget]
      exact (T.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _)))
    · refine ⟨by omega, by omega, ?_⟩
      rw [he, he]
      have hget : (r :: (rest ++ [u, x]))[2]'(by simp [hrest_len]) = rest[1]'(by omega) := by
        simp [List.getElem_append_left (by omega : 1 < rest.length)]
      rw [hget]
      exact (T.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _)))
    · refine ⟨by omega, by omega, ?_⟩
      rw [he, he]
      have hget : (r :: (rest ++ [u, x]))[3]'(by simp [hrest_len]) = rest[2]'(by omega) := by
        simp [List.getElem_append_left (by omega : 2 < rest.length)]
      rw [hget]
      exact (T.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem _)))
    · refine ⟨by omega, by omega, ?_⟩
      rw [he, he]
      have hget : (r :: (rest ++ [u, x]))[4]'(by simp [hrest_len]) = u := by
        simp [List.getElem_append_right (by omega : rest.length ≤ 3), hrest_len]
      rw [hget]
      exact (T.mem_neighborFinset _ _).mp hu_in
    · refine ⟨by omega, by omega, ?_⟩
      rw [he, he]
      have h4 : (r :: (rest ++ [u, x]))[4]'(by simp [hrest_len]) = u := by
        simp [List.getElem_append_right (by omega : rest.length ≤ 3), hrest_len]
      have h5 : (r :: (rest ++ [u, x]))[5]'(by simp [hrest_len]) = x := by
        simp [List.getElem_append_right (by omega : rest.length ≤ 4), hrest_len]
      rw [h4, h5]
      exact hxu.symm
  · left
    have hnc : (T.neighborFinset r).card = 5 := hdeg
    let ls := (T.neighborFinset r).toList
    have hls_len : ls.length = 5 := by rw [Finset.length_toList, hnc]
    have hls_nd : ls.Nodup := Finset.nodup_toList _
    have hr_not : r ∉ ls := by simp [ls, T.mem_neighborFinset]
    obtain ⟨e, he⟩ := equiv_of_list_fin (r :: ls) (by simp [hls_len]) (List.nodup_cons.mpr ⟨hr_not, hls_nd⟩)
    refine ⟨e, adj_iff_of_edges_injective hT [(0,1),(0,2),(0,3),(0,4),(0,5)] rfl (by decide) (by decide) e ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, ?_⟩ <;>
      (rw [he, he]; exact (T.mem_neighborFinset _ _).mp (Finset.mem_toList.mp (List.getElem_mem _)))

/- Section 5: Core tree extraction, `subTree` / `compSum` equivalence, and `embeds_of_split` bridge -/

lemma adj_iff_of_isOrientation {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) (u v : W) : T.Adj u v ↔ D.Adj u v ∨ D.Adj v u := by
  constructor
  · intro h
    by_cases h1 : D.Adj u v
    · exact Or.inl h1
    · exact Or.inr (by_contra fun h2 => h1 ((hO.2 u v h).mpr h2))
  · rintro (h | h)
    · exact hO.1 u v h
    · exact (hO.1 v u h).symm

lemma not_adj_symm_of_isOrientation {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (h : D.Adj u v) : ¬ D.Adj v u :=
  (hO.2 u v (hO.1 u v h)).mp h

lemma walk_no_cycle_avoid {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {c u v : V} (hcu : T.Adj c u) (hcv : T.Adj c v) (huv : u ≠ v)
    (p : T.Walk u v) (hc : c ∉ p.support) : False := by
  classical
  let q := p.toPath
  have hqc : c ∉ q.1.support := fun h => hc (SimpleGraph.Walk.support_toPath_subset_support p h)
  let cyc : T.Walk c c := SimpleGraph.Walk.cons hcu (q.1.concat hcv.symm)
  have hpath : (q.1.concat hcv.symm).IsPath := q.2.concat hqc hcv.symm
  have hcyc : cyc.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      refine ⟨?_, hpath.edges_nodup⟩
      simp only [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton, Sym2.eq_iff, not_or]
      exact ⟨fun h1 => hqc (SimpleGraph.Walk.fst_mem_support_of_mem_edges q.1 h1),
        ⟨fun ⟨h1, _⟩ => T.ne_of_adj hcv h1, fun ⟨_, h2⟩ => huv h2⟩⟩
    · simp [cyc]
    · simpa [cyc, SimpleGraph.Walk.support_cons] using hpath.support_nodup
  exact hT.isAcyclic cyc hcyc

lemma core_isTree {W : Type*} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hn : 3 ≤ Fintype.card W) (L : Finset W)
    (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) :
    let C : Finset W := Finset.univ \ L
    (∀ l ∈ L, ∃! p : W, T.Adj l p) ∧
    (∀ l ∈ L, ∀ p : W, T.Adj l p → p ∈ C) ∧
    (T.induce (C : Set W)).IsTree := by
  classical
  intro C
  have hdegL : ∀ w, w ∈ L ↔ T.degree w = 1 := fun w => by
    rw [hL w, ← T.card_neighborFinset_eq_degree]
    have heq : (Finset.univ.filter fun z => D.Adj w z ∨ D.Adj z w) = T.neighborFinset w := by
      ext z; simp [T.mem_neighborFinset, adj_iff_of_isOrientation hO]
    rw [heq]
  have huniq : ∀ l ∈ L, ∃! p : W, T.Adj l p := by
    intro l hl
    have hc : (T.neighborFinset l).card = 1 := by
      rw [T.card_neighborFinset_eq_degree]; exact (hdegL l).mp hl
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    refine ⟨p, (T.mem_neighborFinset l p).mp (hp ▸ by simp), fun q hq => ?_⟩
    have : q ∈ ({p} : Finset W) := hp ▸ (T.mem_neighborFinset l q).mpr hq
    simpa using this
  have hpC : ∀ l ∈ L, ∀ p : W, T.Adj l p → p ∈ C := by
    intro l hl p hlp
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hpL
    have h2 : ({l, p} : Finset W).card ≤ 2 := Finset.card_le_two
    have hex : ∃ w : W, w ∉ ({l, p} : Finset W) := by
      have hc : (Finset.univ \ ({l, p} : Finset W)).card ≥ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({l, p} : Finset W)).card)
      exact ⟨w, (Finset.mem_sdiff.mp hw).2⟩
    obtain ⟨w, hw⟩ := hex
    obtain ⟨q⟩ := hT.connected.preconnected w l
    obtain ⟨u, v, hu, hv, huv⟩ := walk_exists_crossing_edge (S := ({l, p} : Set W)) q (by simpa using hw) (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hv with hvl | hvp
    · have := (huniq l hl).unique (hvl ▸ huv.symm) hlp
      exact hu (Or.inr this)
    · have := (huniq p hpL).unique (hvp ▸ huv.symm) hlp.symm
      exact hu (Or.inl this)
  refine ⟨huniq, hpC, ?_⟩
  constructor
  · -- Connected
    have hCne : C.Nonempty := by
      obtain ⟨w⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      by_cases hw : w ∈ L
      · obtain ⟨p, hwp, _⟩ := huniq w hw
        exact ⟨p, hpC w hw p hwp⟩
      · exact ⟨w, by simp [C, hw]⟩
    have : Nonempty C := ⟨⟨hCne.choose, hCne.choose_spec⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    let p := (hT.connected.preconnected a.1 b.1).some.toPath
    have hsupp : ∀ u ∈ p.1.support, u ∈ C := by
      intro u hu
      by_cases hua : u = a.1
      · exact hua ▸ a.2
      · by_cases hub : u = b.1
        · exact hub ▸ b.2
        · obtain ⟨x, y, hxy, _, _, hux, huy⟩ := path_internal_two_nbrs p.1 p.2 hu hua hub
          have h2 : ({x, y} : Finset W) ⊆ T.neighborFinset u := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact (T.mem_neighborFinset u _).mpr (by assumption)
          have hc := Finset.card_le_card h2
          rw [Finset.card_pair hxy, T.card_neighborFinset_eq_degree] at hc
          simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro huL; have := (hdegL u).mp huL; omega
    exact ⟨p.1.induce (C : Set W) hsupp⟩
  · -- IsAcyclic
    intro a w hw
    have hmap : (w.map (SimpleGraph.Embedding.induce (G := T) (C : Set W)).toHom).IsCycle :=
      hw.map (SimpleGraph.Embedding.induce (G := T) (C : Set W)).injective
    exact hT.isAcyclic _ hmap

noncomputable def subTree {m : ℕ} (T0 : SimpleGraph (Fin m)) (prev cur : Fin m) : Finset (Fin m) :=
  by classical exact Finset.univ.filter fun x => ∃ p : T0.Walk cur x, prev ∉ p.support

lemma mem_subTree {m : ℕ} {T0 : SimpleGraph (Fin m)} {prev cur x : Fin m} :
    x ∈ subTree T0 prev cur ↔ ∃ p : T0.Walk cur x, prev ∉ p.support := by
  classical simp [subTree]

lemma subTree_adj_closed {m : ℕ} {T0 : SimpleGraph (Fin m)} {r u x y : Fin m}
    (hx : x ∈ subTree T0 r u) (hxy : T0.Adj x y) (hy : y ≠ r) :
    y ∈ subTree T0 r u := by
  obtain ⟨p, hp⟩ := mem_subTree.mp hx
  refine mem_subTree.mpr ⟨p.concat hxy, ?_⟩
  rw [SimpleGraph.Walk.support_concat]
  simp [hp, hy.symm]

lemma subTree_disjoint {m : ℕ} {T0 : SimpleGraph (Fin m)} (hT0 : T0.IsTree)
    {r u v : Fin m} (hru : T0.Adj r u) (hrv : T0.Adj r v) (huv : u ≠ v) :
    Disjoint (subTree T0 r u) (subTree T0 r v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  obtain ⟨pu, hpu⟩ := mem_subTree.mp hxu
  obtain ⟨pv, hpv⟩ := mem_subTree.mp hxv
  have hmem : r ∉ (pu.append pv.reverse).support := by
    intro h
    rw [SimpleGraph.Walk.support_append, List.mem_append] at h
    rcases h with h1 | h2
    · exact hpu h1
    · exact hpv (by
        have h2' : r ∈ pv.reverse.support := List.mem_of_mem_tail h2
        simpa [SimpleGraph.Walk.support_reverse] using h2')
  exact walk_no_cycle_avoid hT0 hru hrv huv (pu.append pv.reverse) hmem

lemma subTree_step_subset {m : ℕ} {T0 : SimpleGraph (Fin m)} (hT0 : T0.IsTree)
    {prev cur nxt : Fin m} (hpc : T0.Adj prev cur) (hcn : T0.Adj cur nxt) (hnp : nxt ≠ prev) :
    subTree T0 cur nxt ⊆ subTree T0 prev cur := by
  intro x hx
  obtain ⟨p, hp⟩ := mem_subTree.mp hx
  have hprev_not : prev ∉ p.support := by
    intro hprev
    let q := p.takeUntil prev hprev
    have hqc : cur ∉ q.support := fun h => hp (SimpleGraph.Walk.support_takeUntil_subset_support p hprev h)
    exact walk_no_cycle_avoid hT0 hcn hpc.symm hnp q hqc
  refine mem_subTree.mpr ⟨SimpleGraph.Walk.cons hcn p, ?_⟩
  simp [hprev_not, T0.ne_of_adj hpc]

lemma subTree_decomp {m : ℕ} {T0 : SimpleGraph (Fin m)} [DecidableRel T0.Adj] (hT0 : T0.IsTree)
    {prev cur : Fin m} (hpc : T0.Adj prev cur) :
    subTree T0 prev cur =
      insert cur (((T0.neighborFinset cur).erase prev).biUnion fun nxt => subTree T0 cur nxt) := by
  classical
  ext x
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase, T0.mem_neighborFinset]
  constructor
  · intro hx
    by_cases hxc : x = cur
    · exact Or.inl hxc
    · right
      obtain ⟨p, hp⟩ := mem_subTree.mp hx
      let q := p.toPath
      have hqp : prev ∉ q.1.support := fun h => hp (SimpleGraph.Walk.support_toPath_subset_support p h)
      rcases q with ⟨qw, hqw⟩
      cases qw with
      | nil => exact absurd rfl hxc
      | @cons _ nxt _ hcn q' =>
        have hnp : nxt ≠ prev := fun h => hqp (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support q'))
        have hcur_not : cur ∉ q'.support := (List.nodup_cons.mp hqw.support_nodup).1
        exact ⟨nxt, ⟨hnp, hcn⟩, mem_subTree.mpr ⟨q', hcur_not⟩⟩
  · rintro (rfl | ⟨nxt, ⟨hnp, hcn⟩, hx⟩)
    · exact mem_subTree.mpr ⟨SimpleGraph.Walk.nil, by simp [T0.ne_of_adj hpc]⟩
    · exact subTree_step_subset hT0 hpc hcn hnp hx

lemma subTree_erase_root {m : ℕ} {T0 : SimpleGraph (Fin m)} [DecidableRel T0.Adj] (hT0 : T0.IsTree)
    (r : Fin m) :
    Finset.univ.erase r = (T0.neighborFinset r).biUnion fun u => subTree T0 r u := by
  classical
  ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, T0.mem_neighborFinset]
  constructor
  · intro hxr
    let q := (hT0.connected.preconnected r x).some.toPath
    rcases q with ⟨qw, hqw⟩
    cases qw with
    | nil => exact absurd rfl hxr
    | @cons _ u _ hru q' =>
      have hr_not : r ∉ q'.support := (List.nodup_cons.mp hqw.support_nodup).1
      exact ⟨u, hru, mem_subTree.mpr ⟨q', hr_not⟩⟩
  · rintro ⟨u, hru, hx⟩
    obtain ⟨p, hp⟩ := mem_subTree.mp hx
    rintro rfl
    exact hp (SimpleGraph.Walk.end_mem_support p)

lemma compSumAux_eq_sum {m : ℕ} {T0 : SimpleGraph (Fin m)} [DecidableRel T0.Adj] (hT0 : T0.IsTree)
    (edges : List (ℕ × ℕ)) (hnodup : (edges.map fun p => s(p.1, p.2)).Nodup)
    (hbound : ∀ p ∈ edges, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2)
    (hadj : ∀ a b : Fin m, T0.Adj a b ↔ edgesAdj edges a.1 b.1)
    (k : Fin m → ℕ) (kList : List ℕ) (hkList : ∀ i : Fin m, kList.getD i.1 0 = k i) :
    ∀ fuel : ℕ, ∀ prev cur : Fin m, T0.Adj prev cur → (subTree T0 prev cur).card ≤ fuel →
      compSumAux edges kList fuel prev.1 cur.1 = ∑ x ∈ subTree T0 prev cur, (1 + k x)
  | 0, prev, cur, hpc, hle => by
    have hmem : cur ∈ subTree T0 prev cur := mem_subTree.mpr ⟨SimpleGraph.Walk.nil, by simp [T0.ne_of_adj hpc]⟩
    have hpos : 0 < (subTree T0 prev cur).card := Finset.card_pos.mpr ⟨cur, hmem⟩
    omega
  | fuel + 1, prev, cur, hpc, hle => by
    classical
    simp only [compSumAux, hkList cur]
    let nbrs := edges.filterMap fun (a, b) =>
      if a == cur.1 && b != prev.1 then some b
      else if b == cur.1 && a != prev.1 then some a
      else none
    have hnbrs_nodup : nbrs.Nodup := by
      have haux : ∀ (l : List (ℕ × ℕ)), (l.map fun p => s(p.1, p.2)).Nodup →
          (∀ p ∈ l, p.1 ≠ p.2) →
          (l.filterMap fun (a, b) =>
            if a == cur.1 && b != prev.1 then some b
            else if b == cur.1 && a != prev.1 then some a
            else none).Nodup := by
        intro l
        induction l with
        | nil => intros; simp
        | cons e es ih =>
          intro hndl hne
          simp only [List.map_cons, List.nodup_cons] at hndl
          have hih := ih hndl.2 (fun p hp => hne p (List.mem_cons_of_mem _ hp))
          simp only [List.filterMap_cons]
          rcases e with ⟨a, b⟩
          split_ifs with h1 h2
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
            rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hih⟩
            rw [List.mem_filterMap] at hmem
            rcases hmem with ⟨⟨a', b'⟩, hmem', hsome⟩
            apply hndl.1
            rw [List.mem_map]
            refine ⟨(a', b'), hmem', ?_⟩
            split_ifs at hsome with h1' h2'
            · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1'
              injection hsome with hb'; subst hb'; rw [h1.1, h1'.1]
            · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2'
              injection hsome with ha'; subst ha'; rw [h1.1, h2'.1, Sym2.eq_swap]
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
            rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hih⟩
            rw [List.mem_filterMap] at hmem
            rcases hmem with ⟨⟨a', b'⟩, hmem', hsome⟩
            apply hndl.1
            rw [List.mem_map]
            refine ⟨(a', b'), hmem', ?_⟩
            split_ifs at hsome with h1' h2'
            · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1'
              injection hsome with hb'; subst hb'; rw [h2.1, h1'.1, Sym2.eq_swap]
            · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2'
              injection hsome with ha'; subst ha'; rw [h2.1, h2'.1]
          · exact hih
      exact haux edges hnodup (fun p hp => (hbound p hp).2.2)
    have hnbrs_mem : ∀ z : ℕ, z ∈ nbrs ↔ ∃ hz : z < m, (⟨z, hz⟩ : Fin m) ∈ (T0.neighborFinset cur).erase prev := by
      intro z
      simp only [nbrs, List.mem_filterMap, Finset.mem_erase, T0.mem_neighborFinset, hadj, edgesAdj]
      constructor
      · rintro ⟨⟨a, b⟩, hab, hsome⟩
        have hb := hbound (a, b) hab
        split_ifs at hsome with h1 h2
        · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
          injection hsome with hz; subst hz
          exact ⟨hb.2.1, ⟨fun h => h1.2 (congrArg Fin.val h), Or.inl (by rwa [← h1.1])⟩⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
          injection hsome with hz; subst hz
          exact ⟨hb.1, ⟨fun h => h2.2 (congrArg Fin.val h), Or.inr (by rwa [← h2.1])⟩⟩
      · rintro ⟨hz, hne, hmem | hmem⟩
        · refine ⟨(cur.1, z), hmem, ?_⟩
          have hne' : z ≠ prev.1 := fun h => hne (Fin.ext h)
          simp [hne']
        · refine ⟨(z, cur.1), hmem, ?_⟩
          have hne' : z ≠ prev.1 := fun h => hne (Fin.ext h)
          have hne2 : z ≠ cur.1 := (hbound (z, cur.1) hmem).2.2
          simp [hne', hne2]
    have hfold : ∀ (l : List ℕ) (f : ℕ → ℕ), l.foldl (fun acc x => acc + f x) 0 = (l.map f).sum := by
      intro l f
      have hgen : ∀ acc, l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
        induction l with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp [ih, Nat.add_assoc]
      simpa using hgen 0
    rw [hfold, subTree_decomp hT0 hpc]
    have hcur_not : cur ∉ ((T0.neighborFinset cur).erase prev).biUnion fun nxt => subTree T0 cur nxt := by
      simp only [Finset.mem_biUnion, Finset.mem_erase, T0.mem_neighborFinset, not_exists, not_and]
      intro nxt _ hmem
      obtain ⟨p, hp⟩ := mem_subTree.mp hmem
      exact hp (SimpleGraph.Walk.end_mem_support p)
    rw [Finset.sum_insert hcur_not]
    have hdisj : Set.PairwiseDisjoint (↑((T0.neighborFinset cur).erase prev) : Set (Fin m))
        (fun nxt => subTree T0 cur nxt) := by
      intro n1 hn1 n2 hn2 hne
      simp only [Finset.mem_coe, Finset.mem_erase, T0.mem_neighborFinset] at hn1 hn2
      exact subTree_disjoint hT0 hn1.2 hn2.2 hne
    rw [Finset.sum_biUnion hdisj]
    congr 1
    -- Match `(nbrs.map (compSumAux edges kList fuel cur.1)).sum` with `∑ nxt ∈ erase ..., ∑ x ∈ subTree cur nxt, (1 + k x)`
    rw [← List.sum_toFinset _ hnbrs_nodup]
    refine Finset.sum_bij (fun z hz => ⟨z, ((hnbrs_mem z).mp (List.mem_toFinset.mp hz)).1⟩) ?_ ?_ ?_ ?_
    · intro z hz; exact ((hnbrs_mem z).mp (List.mem_toFinset.mp hz)).2
    · intro z1 _ z2 _ h; exact congrArg Fin.val h
    · intro nxt hnxt; exact ⟨nxt.1, List.mem_toFinset.mpr ((hnbrs_mem nxt.1).mpr ⟨nxt.2, hnxt⟩), Fin.eta nxt _⟩
    · intro z hz
      have hmem := ((hnbrs_mem z).mp (List.mem_toFinset.mp hz)).2
      simp only [Finset.mem_erase, T0.mem_neighborFinset] at hmem
      have hsub : subTree T0 cur ⟨z, ((hnbrs_mem z).mp (List.mem_toFinset.mp hz)).1⟩ ⊂ subTree T0 prev cur := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subTree_step_subset hT0 hpc hmem.2 hmem.1, fun heq => ?_⟩
        have hcur_in : cur ∈ subTree T0 prev cur := mem_subTree.mpr ⟨SimpleGraph.Walk.nil, by simp [T0.ne_of_adj hpc]⟩
        rw [← heq] at hcur_in
        obtain ⟨p, hp⟩ := mem_subTree.mp hcur_in
        exact hp (SimpleGraph.Walk.end_mem_support p)
      have hcard_lt : (subTree T0 cur ⟨z, ((hnbrs_mem z).mp (List.mem_toFinset.mp hz)).1⟩).card < (subTree T0 prev cur).card :=
        Finset.card_lt_card hsub
      exact compSumAux_eq_sum hT0 edges hnodup hbound hadj k kList hkList fuel cur _ hmem.2 (by omega)

/- Section 6: `sortDescBy`, `embeds_of_split` bridge, and main theorem -/

def insertDescBy {α : Type*} (f : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x ≥ f y then x :: y :: ys else y :: insertDescBy f x ys

def sortDescBy {α : Type*} (f : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertDescBy f x (sortDescBy f xs)

lemma insertDescBy_map {α : Type*} (f : α → ℕ) (x : α) (l : List α) :
    (insertDescBy f x l).map f = insertDesc (f x) (l.map f) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertDescBy, List.map_cons, insertDesc]
    split_ifs <;> simp [ih]

lemma sortDescBy_map {α : Type*} (f : α → ℕ) (l : List α) :
    (sortDescBy f l).map f = sortDesc (l.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortDescBy, insertDescBy_map, ih, sortDesc]

lemma insertDescBy_perm {α : Type*} (f : α → ℕ) (x : α) (l : List α) :
    (insertDescBy f x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertDescBy]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

lemma sortDescBy_perm {α : Type*} (f : α → ℕ) (l : List α) :
    (sortDescBy f l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertDescBy_perm f x _).trans (ih.cons x)

lemma insertDesc_pairwise (x : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [List.pairwise_cons] at hl
    simp only [insertDesc]
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hl⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hzy
      · exact hxy
      · exact le_trans (hl.1 z hzy) hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hl.2⟩
      have hmem : z ∈ x :: ys := (insertDesc_perm x ys).subset hz
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hzy
      · omega
      · exact hl.1 z hzy

lemma sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_pairwise x _ ih

lemma eq_of_perm_pairwise_ge {l1 l2 : List ℕ} (hp : l1.Perm l2)
    (h1 : l1.Pairwise (· ≥ ·)) (h2 : l2.Pairwise (· ≥ ·)) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => exact List.Perm.nil_eq hp
  | cons x xs ih =>
    cases l2 with
    | nil => exact absurd hp.symm (by simp)
    | cons y ys =>
      simp only [List.pairwise_cons] at h1 h2
      have hx_in : x ∈ y :: ys := hp.subset List.mem_cons_self
      have hy_in : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
      have hxy : x = y := by
        have hle1 : x ≤ y := by
          simp only [List.mem_cons] at hx_in
          rcases hx_in with rfl | h; exact le_rfl; exact h2.1 x h
        have hle2 : y ≤ x := by
          simp only [List.mem_cons] at hy_in
          rcases hy_in with rfl | h; exact le_rfl; exact h1.1 y h
        omega
      subst hxy
      congr 1
      exact ih (hp.cons_inv) h1.2 h2.2

lemma sortDesc_eq_of_perm {l1 l2 : List ℕ} (hp : l1.Perm l2) : sortDesc l1 = sortDesc l2 :=
  eq_of_perm_pairwise_ge ((sortDesc_perm l1).trans (hp.trans (sortDesc_perm l2).symm))
    (sortDesc_pairwise l1) (sortDesc_pairwise l2)

lemma reqCap_eq_of_perm {l1 l2 : List ℕ} (hp : l1.Perm l2) : reqCap l1 = reqCap l2 := by
  simp [reqCap, sortDesc_eq_of_perm hp]

lemma listSum_eq_of_perm {l1 l2 : List ℕ} (hp : l1.Perm l2) : listSum l1 = listSum l2 := by
  rw [listSum_eq_sum, listSum_eq_sum, hp.sum_eq]

lemma splitBasesList_perm {m : ℕ} {T0 : SimpleGraph (Fin m)} [DecidableRel T0.Adj]
    (edges : List (ℕ × ℕ)) (hnodup : (edges.map fun p => s(p.1, p.2)).Nodup)
    (hbound : ∀ p ∈ edges, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2)
    (hadj : ∀ a b : Fin m, T0.Adj a b ↔ edgesAdj edges a.1 b.1)
    (kList : List ℕ) (mask : ℕ) (r : Fin m)
    (dir : Fin m → Fin m → Prop) [DecidableRel dir]
    (hdir_mask : ∀ idx (hidx : idx < edges.length),
      (((mask >>> idx) &&& 1) == 0) = true ↔
        dir ⟨edges[idx].1, (hbound _ (List.getElem_mem hidx)).1⟩
            ⟨edges[idx].2, (hbound _ (List.getElem_mem hidx)).2.1⟩)
    (hdir_symm : ∀ a b : Fin m, T0.Adj a b → (dir a b ↔ ¬ dir b a)) :
    let (outB, inB) := splitBasesList (precompNbrs m edges kList r.1) mask
    let sz : Fin m → ℕ := fun u => compSum m edges kList r.1 u.1
    let outNbrs := ((T0.neighborFinset r).filter fun u => dir r u).toList
    let inNbrs := ((T0.neighborFinset r).filter fun u => ¬ dir r u).toList
    (outNbrs.map sz).Perm outB ∧ (inNbrs.map sz).Perm inB := by
  classical
  -- Prove a general induction over prefixes/suffixes of `edges` with offset `idx0`
  have hgo : ∀ (idx0 : ℕ) (es : List (ℕ × ℕ))
      (hes : ∀ j (hj : j < es.length), ∃ h' : idx0 + j < edges.length, edges[idx0 + j]'h' = es[j]'hj)
      (hnd : (es.map fun p => s(p.1, p.2)).Nodup)
      (hb : ∀ p ∈ es, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2)
      (outAcc inAcc : List ℕ),
      let recNbrs := precompNbrs.go m edges kList r.1 idx0 es
      let (outRes, inRes) := splitBasesList.go mask recNbrs outAcc inAcc
      let esOut := es.filterMap fun (a, b) =>
        if ha : a = r.1 then
          if hb' : b < m then if dir r ⟨b, hb'⟩ then some (compSum m edges kList r.1 b) else none else none
        else if hb'' : b = r.1 then
          if ha' : a < m then if dir r ⟨a, ha'⟩ then some (compSum m edges kList r.1 a) else none else none
        else none
      let esIn := es.filterMap fun (a, b) =>
        if ha : a = r.1 then
          if hb' : b < m then if ¬ dir r ⟨b, hb'⟩ then some (compSum m edges kList r.1 b) else none else none
        else if hb'' : b = r.1 then
          if ha' : a < m then if ¬ dir r ⟨a, ha'⟩ then some (compSum m edges kList r.1 a) else none else none
        else none
      outRes.Perm (esOut ++ outAcc) ∧ inRes.Perm (esIn ++ inAcc) := by
    intro idx0 es
    induction es generalizing idx0 with
    | nil =>
      intro _ _ _ outAcc inAcc
      exact ⟨List.Perm.refl _, List.Perm.refl _⟩
    | cons e rest ih =>
      intro hes hnd hb outAcc inAcc
      rcases e with ⟨a, b⟩
      have h0 := hes 0 (by simp)
      rcases h0 with ⟨h0lt, h0eq⟩
      have hbe := hb (a, b) List.mem_cons_self
      have hdm := hdir_mask idx0 (by simpa using h0lt)
      simp only [Nat.add_zero] at h0eq
      have hdm' : (((mask >>> idx0) &&& 1) == 0) = true ↔ dir ⟨a, hbe.1⟩ ⟨b, hbe.2.1⟩ := by
        simpa [h0eq] using hdm
      have hih := ih (idx0 + 1)
        (fun j hj => by
          obtain ⟨h', heq⟩ := hes (j + 1) (by simpa using hj)
          refine ⟨by omega, ?_⟩
          have : idx0 + (j + 1) = idx0 + 1 + j := by omega
          simpa [this] using heq)
        (by simp only [List.map_cons, List.nodup_cons] at hnd; exact hnd.2)
        (fun p hp => hb p (List.mem_cons_of_mem _ hp))
      have hab_adj : T0.Adj ⟨a, hbe.1⟩ ⟨b, hbe.2.1⟩ := by
        rw [hadj]; left
        have hmem : edges[idx0] ∈ edges := List.getElem_mem h0lt
        rw [h0eq] at hmem
        exact hmem
      by_cases har : a = r.1
      · have har' : (⟨a, hbe.1⟩ : Fin m) = r := Fin.ext har
        have hdm'' : (((mask >>> idx0) &&& 1) == 0) = true ↔ dir r ⟨b, hbe.2.1⟩ := har' ▸ hdm'
        simp only [precompNbrs.go, har, beq_self_eq_true, ↓reduceIte, splitBasesList.go,
          List.filterMap_cons, hbe.2.1, ↓reduceDIte]
        by_cases hdir : dir r ⟨b, hbe.2.1⟩
        · have hbit : (((mask >>> idx0) &&& 1) == 0) = true := hdm''.mpr hdir
          simp only [hbit, beq_self_eq_true, ↓reduceIte, hdir, not_true_eq_false]
          obtain ⟨ho, hi⟩ := hih (compSum m edges kList r.1 b :: outAcc) inAcc
          exact ⟨ho.trans (List.perm_middle), hi⟩
        · have hbit : (((mask >>> idx0) &&& 1) == 0) = false := by
            cases hb0 : (((mask >>> idx0) &&& 1) == 0)
            · rfl
            · exact absurd (hdm''.mp hb0) hdir
          simp only [hbit, ↓reduceIte, hdir, not_false_eq_true]
          obtain ⟨ho, hi⟩ := hih outAcc (compSum m edges kList r.1 b :: inAcc)
          exact ⟨ho, hi.trans (List.perm_middle)⟩
      · by_cases hbr : b = r.1
        · have hbr' : (⟨b, hbe.2.1⟩ : Fin m) = r := Fin.ext hbr
          have hdm'' : (((mask >>> idx0) &&& 1) == 0) = true ↔ dir ⟨a, hbe.1⟩ r := hbr' ▸ hdm'
          have hsym := hdir_symm r ⟨a, hbe.1⟩ (hbr' ▸ hab_adj.symm)
          simp only [precompNbrs.go, beq_iff_eq, har, ↓reduceIte, hbr, splitBasesList.go,
            List.filterMap_cons, hbe.1, ↓reduceDIte]
          by_cases hdir : dir r ⟨a, hbe.1⟩
          · have hbit : (((mask >>> idx0) &&& 1) == 0) = false := by
              cases hb0 : (((mask >>> idx0) &&& 1) == 0)
              · rfl
              · exact absurd (hdm''.mp hb0) (hsym.mp hdir)
            simp only [hbit, ↓reduceIte, hdir, not_true_eq_false]
            obtain ⟨ho, hi⟩ := hih (compSum m edges kList r.1 a :: outAcc) inAcc
            exact ⟨ho.trans (List.perm_middle), hi⟩
          · have hbit : (((mask >>> idx0) &&& 1) == 0) = true := hdm''.mpr (by
              by_contra hna; exact hdir (hsym.mpr hna))
            simp only [hbit, Bool.true_eq_false, ↓reduceIte, hdir, not_false_eq_true]
            obtain ⟨ho, hi⟩ := hih outAcc (compSum m edges kList r.1 a :: inAcc)
            exact ⟨ho, hi.trans (List.perm_middle)⟩
        · simp only [precompNbrs.go, beq_iff_eq, har, hbr, ↓reduceIte, List.filterMap_cons, ↓reduceDIte]
          exact hih outAcc inAcc
  obtain ⟨ho, hi⟩ := hgo 0 edges (fun j hj => ⟨by simpa using hj, by simp⟩) hnodup hbound [] []
  simp only [List.append_nil] at ho hi
  -- Now show `(outNbrs.map sz).Perm esOut` and `(inNbrs.map sz).Perm esIn`
  have hpair : ∀ (P : Fin m → Prop) [DecidablePred P],
      let esP := edges.filterMap fun (a, b) =>
        if ha : a = r.1 then
          if hb' : b < m then if P ⟨b, hb'⟩ then some (⟨b, hb'⟩ : Fin m) else none else none
        else if hb'' : b = r.1 then
          if ha' : a < m then if P ⟨a, ha'⟩ then some (⟨a, ha'⟩ : Fin m) else none else none
        else none
      (((T0.neighborFinset r).filter P).toList).Perm esP := by
    intro P _ esP
    have hnd_esP : esP.Nodup := by
      have haux : ∀ (l : List (ℕ × ℕ)), (l.map fun p => s(p.1, p.2)).Nodup →
          (l.filterMap fun (a, b) =>
            if ha : a = r.1 then
              if hb' : b < m then if P ⟨b, hb'⟩ then some (⟨b, hb'⟩ : Fin m) else none else none
            else if hb'' : b = r.1 then
              if ha' : a < m then if P ⟨a, ha'⟩ then some (⟨a, ha'⟩ : Fin m) else none else none
            else none).Nodup := by
        intro l
        induction l with
        | nil => intros; simp
        | cons e es ih =>
          intro hndl
          simp only [List.map_cons, List.nodup_cons] at hndl
          have hih := ih hndl.2
          rcases e with ⟨a, b⟩
          simp only [List.filterMap_cons]
          split_ifs with h1 h2 h3 h4 h5 h6
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hih⟩
            rw [List.mem_filterMap] at hmem
            rcases hmem with ⟨⟨a', b'⟩, hmem', hsome⟩
            apply hndl.1; rw [List.mem_map]; refine ⟨(a', b'), hmem', ?_⟩
            split_ifs at hsome with g1 g2 g3 g4 g5 g6
            · injection hsome with hfin; have := congrArg Fin.val hfin; dsimp at this; subst this; rw [h1, g1]
            · injection hsome with hfin; have := congrArg Fin.val hfin; dsimp at this; subst this; rw [h1, g4, Sym2.eq_swap]
          · exact hih
          · exact hih
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hih⟩
            rw [List.mem_filterMap] at hmem
            rcases hmem with ⟨⟨a', b'⟩, hmem', hsome⟩
            apply hndl.1; rw [List.mem_map]; refine ⟨(a', b'), hmem', ?_⟩
            split_ifs at hsome with g1 g2 g3 g4 g5 g6
            · injection hsome with hfin; have := congrArg Fin.val hfin; dsimp at this; subst this; rw [h4, g1, Sym2.eq_swap]
            · injection hsome with hfin; have := congrArg Fin.val hfin; dsimp at this; subst this; rw [h4, g4]
          · exact hih
          · exact hih
          · exact hih
      exact haux edges hnodup
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd_esP).mpr fun u => ?_
    simp only [Finset.mem_toList, Finset.mem_filter, T0.mem_neighborFinset, hadj, edgesAdj, esP,
      List.mem_filterMap]
    constructor
    · rintro ⟨hru | hur, hPu⟩
      · refine ⟨(r.1, u.1), hru, ?_⟩
        simp [u.2, hPu]
      · refine ⟨(u.1, r.1), hur, ?_⟩
        have hne : u.1 ≠ r.1 := (hbound (u.1, r.1) hur).2.2
        simp [hne, u.2, hPu]
    · rintro ⟨⟨a, b⟩, hab, hsome⟩
      split_ifs at hsome with h1 h2 h3 h4 h5 h6
      · injection hsome with hfin; subst hfin
        exact ⟨Or.inl (h1 ▸ hab), h3⟩
      · injection hsome with hfin; subst hfin
        exact ⟨Or.inr (h4 ▸ hab), h6⟩
  have hmap_filter : ∀ (l : List (ℕ × ℕ)) (P : Fin m → Prop) [DecidablePred P],
      (l.filterMap fun (a, b) =>
        if ha : a = r.1 then
          if hb' : b < m then if P ⟨b, hb'⟩ then some (⟨b, hb'⟩ : Fin m) else none else none
        else if hb'' : b = r.1 then
          if ha' : a < m then if P ⟨a, ha'⟩ then some (⟨a, ha'⟩ : Fin m) else none else none
        else none).map (fun u => compSum m edges kList r.1 u.1) =
      l.filterMap fun (a, b) =>
        if ha : a = r.1 then
          if hb' : b < m then if P ⟨b, hb'⟩ then some (compSum m edges kList r.1 b) else none else none
        else if hb'' : b = r.1 then
          if ha' : a < m then if P ⟨a, ha'⟩ then some (compSum m edges kList r.1 a) else none else none
        else none := by
    intro l P _
    induction l with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨a, b⟩
      simp only [List.filterMap_cons]
      by_cases h1 : a = r.1
      · by_cases h2 : b < m
        · by_cases h3 : P ⟨b, h2⟩
          · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, List.map_cons, ih]
          · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, ih]
        · simp only [h1, h2, ↓reduceDIte, ih]
      · by_cases h4 : b = r.1
        · by_cases h5 : a < m
          · by_cases h6 : P ⟨a, h5⟩
            · simp only [h1, h4, h5, h6, ↓reduceDIte, ↓reduceIte, List.map_cons, ih]
            · simp only [h1, h4, h5, h6, ↓reduceDIte, ↓reduceIte, ih]
          · simp only [h1, h4, h5, ↓reduceDIte, ih]
        · simp only [h1, h4, ↓reduceDIte, ih]
  refine ⟨?_, ?_⟩
  · have hp1 := (hpair (fun u => dir r u)).map (fun u => compSum m edges kList r.1 u.1)
    rw [hmap_filter edges (fun u => dir r u)] at hp1
    exact hp1.trans ho.symm
  · have hp2 := (hpair (fun u => ¬ dir r u)).map (fun u => compSum m edges kList r.1 u.1)
    rw [hmap_filter edges (fun u => ¬ dir r u)] at hp2
    exact hp2.trans hi.symm

lemma embeds_of_core_window {n m : ℕ} (hn : 10 ≤ n) (_hm : m = n - 5)
    (ih : ∀ m', 2 ≤ m' → m' < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m' → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m' - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) (_hLcard : L.card = 5)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (eC : Fin m ≃ (Finset.univ \ L : Finset W))
    (edges : List (ℕ × ℕ)) (hnodup : (edges.map fun p => s(p.1, p.2)).Nodup)
    (hbound : ∀ p ∈ edges, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2)
    (hadj : ∀ a b : Fin m, T.Adj (eC a).1 (eC b).1 ↔ edgesAdj edges a.1 b.1)
    (k : Fin m → ℕ) (kList : List ℕ) (hkList : ∀ i : Fin m, kList.getD i.1 0 = k i)
    (hk_eq : ∀ i : Fin m, k i = #{l ∈ L | T.Adj (eC i).1 l})
    (mask : ℕ)
    (hmask : ∀ idx (hidx : idx < edges.length),
      (((mask >>> idx) &&& 1) == 0) = true ↔
        D.Adj (eC ⟨edges[idx].1, (hbound _ (List.getElem_mem hidx)).1⟩).1
              (eC ⟨edges[idx].2, (hbound _ (List.getElem_mem hidx)).2.1⟩).1)
    (r : Fin m) (v : V) (hv_pos : 1 ≤ #{u | G.Adj v u})
    (hlo : max (reqCap (splitBasesList (precompNbrs m edges kList r.1) mask).1)
        (listSum (splitBasesList (precompNbrs m edges kList r.1) mask).1 + #{l ∈ L | D.Adj (eC r).1 l}) ≤
        #{u | G.Adj v u})
    (hhi : #{u | G.Adj v u} ≤ (2 * n - 3) -
      max (reqCap (splitBasesList (precompNbrs m edges kList r.1) mask).2)
        (listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 + #{l ∈ L | D.Adj l (eC r).1})) :
    Embeds D G := by
  classical
  let C : Finset W := Finset.univ \ L
  obtain ⟨huniq, hpC, hTC⟩ := core_isTree hT hO (by omega) L hL
  let c : Fin m → W := fun i => (eC i).1
  let T0 : SimpleGraph (Fin m) := SimpleGraph.comap c T
  have hT0_adj : ∀ a b : Fin m, T0.Adj a b ↔ edgesAdj edges a.1 b.1 := hadj
  let hT0_iso : T0 ≃g T.induce (C : Set W) :=
    { toEquiv := eC
      map_rel_iff' := by intro a b; rfl }
  have hT0 : T0.IsTree := by
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin m) := ⟨eC.symm hTC.connected.nonempty.some⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨p⟩ := hTC.connected.preconnected (eC a) (eC b)
      exact ⟨(p.map hT0_iso.symm.toHom).copy
        (show hT0_iso.symm.toHom (eC a) = a from eC.symm_apply_apply a)
        (show hT0_iso.symm.toHom (eC b) = b from eC.symm_apply_apply b)⟩
    · intro a w hw
      exact hTC.isAcyclic _ (hw.map (f := hT0_iso.toHom) (show Function.Injective hT0_iso.toHom from fun _ _ h => eC.injective h))
  let sz : Fin m → ℕ := fun u => compSum m edges kList r.1 u.1
  let outNbrs := ((T0.neighborFinset r).filter fun u => D.Adj (c r) (c u)).toList
  let inNbrs := ((T0.neighborFinset r).filter fun u => ¬ D.Adj (c r) (c u)).toList
  have hperm := splitBasesList_perm (T0 := T0) edges hnodup hbound hT0_adj kList mask r
    (fun a b => D.Adj (c a) (c b)) hmask
    (fun a b hab => hO.2 (c a) (c b) hab)
  have hpermOut : (outNbrs.map sz).Perm (splitBasesList (precompNbrs m edges kList r.1) mask).1 := hperm.1
  have hpermIn : (inNbrs.map sz).Perm (splitBasesList (precompNbrs m edges kList r.1) mask).2 := hperm.2
  let outS := sortDescBy sz outNbrs
  let inS := sortDescBy sz inNbrs
  have houtS_nd : outS.Nodup := (sortDescBy_perm sz outNbrs).nodup_iff.mpr (Finset.nodup_toList _)
  have hinS_nd : inS.Nodup := (sortDescBy_perm sz inNbrs).nodup_iff.mpr (Finset.nodup_toList _)
  have houtS_map : outS.map sz = sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1 := by
    rw [sortDescBy_map]; exact sortDesc_eq_of_perm hpermOut
  have hinS_map : inS.map sz = sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2 := by
    rw [sortDescBy_map]; exact sortDesc_eq_of_perm hpermIn
  have houtS_mem : ∀ u : Fin m, u ∈ outS ↔ T0.Adj r u ∧ D.Adj (c r) (c u) := fun u => by
    rw [(sortDescBy_perm sz outNbrs).mem_iff]
    simp [outNbrs, T0.mem_neighborFinset]
  have hinS_mem : ∀ u : Fin m, u ∈ inS ↔ T0.Adj r u ∧ D.Adj (c u) (c r) := fun u => by
    rw [(sortDescBy_perm sz inNbrs).mem_iff]
    simp only [inNbrs, Finset.mem_toList, Finset.mem_filter, T0.mem_neighborFinset]
    constructor
    · rintro ⟨hru, hnd⟩
      exact ⟨hru, by_contra fun h2 => hnd ((hO.2 (c r) (c u) hru).mpr h2)⟩
    · rintro ⟨hru, hdu⟩
      exact ⟨hru, not_adj_symm_of_isOrientation hO hdu⟩
  -- Core vertex of any w : W
  let coreOf : W → Fin m := fun w =>
    if hw : w ∈ C then eC.symm ⟨w, hw⟩
    else
      have hl : w ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hw; exact hw
      eC.symm ⟨(huniq w hl).choose, hpC w hl _ (huniq w hl).choose_spec.1⟩
  have hcore_C : ∀ i : Fin m, coreOf (c i) = i := fun i => by
    have hmem : c i ∈ C := (eC i).2
    simp [coreOf, hmem, c]
  have hcore_L : ∀ l ∈ L, ∀ i : Fin m, coreOf l = i ↔ T.Adj (c i) l := by
    intro l hl i
    have hnotC : l ∉ C := by simp [C, hl]
    simp only [coreOf, hnotC, ↓reduceDIte]
    constructor
    · intro h
      have h1 : (⟨(huniq l hl).choose, hpC l hl _ (huniq l hl).choose_spec.1⟩ : C) = eC i :=
        (eC.symm_apply_eq).mp h
      have h2 : (huniq l hl).choose = c i := congrArg Subtype.val h1
      exact (h2 ▸ (huniq l hl).choose_spec.1).symm
    · intro h
      have h2 : (huniq l hl).choose = c i := ((huniq l hl).choose_spec.2 (c i) h.symm).symm
      rw [eC.symm_apply_eq]
      exact Subtype.ext h2
  -- First step from r for any x ≠ r
  have hex_branch : ∀ x : Fin m, x ≠ r → ∃ u ∈ T0.neighborFinset r, x ∈ subTree T0 r u := fun x hx => by
    have hmem : x ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
    rw [subTree_erase_root hT0 r, Finset.mem_biUnion] at hmem
    exact hmem
  let branchOf : ∀ x : Fin m, x ≠ r → Fin m := fun x hx => (hex_branch x hx).choose
  have hbranch_adj : ∀ x (hx : x ≠ r), T0.Adj r (branchOf x hx) := fun x hx =>
    (T0.mem_neighborFinset r _).mp (hex_branch x hx).choose_spec.1
  have hbranch_mem : ∀ x (hx : x ≠ r), x ∈ subTree T0 r (branchOf x hx) := fun x hx =>
    (hex_branch x hx).choose_spec.2
  have hbranch_uniq : ∀ x (hx : x ≠ r) (u : Fin m), T0.Adj r u → x ∈ subTree T0 r u → branchOf x hx = u := by
    intro x hx u hru hxu
    by_contra hne
    exact Finset.disjoint_left.mp (subTree_disjoint hT0 (hbranch_adj x hx) hru hne) (hbranch_mem x hx) hxu
  -- Leaf enumerations at t = c r
  let outL : Finset W := L.filter fun l => D.Adj (c r) l
  let inL : Finset W := L.filter fun l => D.Adj l (c r)
  let eOutL : outL ≃ Fin outL.card := Fintype.equivFinOfCardEq (Fintype.card_coe outL)
  let eInL : inL ≃ Fin inL.card := Fintype.equivFinOfCardEq (Fintype.card_coe inL)
  have houtL_inL_disj : ∀ w, ¬ (w ∈ outL ∧ w ∈ inL) := fun w ⟨h1, h2⟩ =>
    not_adj_symm_of_isOrientation hO (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  -- Define ρ : W → ℤ
  let ρ : W → ℤ := fun w =>
    if hw : w = c r then 0
    else if ho : w ∈ outL then (outS.length + 1 + (eOutL ⟨w, ho⟩).1 : ℤ)
    else if hi : w ∈ inL then -((inS.length + 1 + (eInL ⟨w, hi⟩).1 : ℤ))
    else
      have hne : coreOf w ≠ r := by
        intro hcr
        by_cases hwC : w ∈ C
        · have : eC.symm ⟨w, hwC⟩ = r := by simpa [coreOf, hwC] using hcr
          have : (⟨w, hwC⟩ : C) = eC r := (eC.symm_apply_eq).mp this
          exact hw (congrArg Subtype.val this)
        · have hl : w ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwC; exact hwC
          have hadj_rw : T.Adj (c r) w := (hcore_L w hl r).mp hcr
          rcases (adj_iff_of_isOrientation hO (c r) w).mp hadj_rw with h1 | h2
          · exact ho (Finset.mem_filter.mpr ⟨hl, h1⟩)
          · exact hi (Finset.mem_filter.mpr ⟨hl, h2⟩)
      let u := branchOf (coreOf w) hne
      if D.Adj (c r) (c u) then (outS.idxOf u + 1 : ℤ)
      else -((inS.idxOf u + 1 : ℤ))
  -- Verify h0 : ∀ w, ρ w = 0 ↔ w = c r
  have h0 : ∀ w : W, ρ w = 0 ↔ w = c r := by
    intro w
    dsimp only [ρ]
    split_ifs with h1 h2 h3 h4
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun h => by exfalso; omega, fun h => absurd h h1⟩
    · exact ⟨fun h => by exfalso; omega, fun h => absurd h h1⟩
    · exact ⟨fun h => by exfalso; omega, fun h => absurd h h1⟩
    · exact ⟨fun h => by exfalso; omega, fun h => absurd h h1⟩
  -- Verify hadj
  have hadj_ρ : ∀ x y, D.Adj x y → (x = c r → 0 < ρ y) ∧ (y = c r → ρ x < 0) ∧ (x ≠ c r → y ≠ c r → ρ x = ρ y) := by
    intro x y hxy
    have hTxy : T.Adj x y := hO.1 x y hxy
    have hxy_ne : x ≠ y := T.ne_of_adj hTxy
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hy_ne : y ≠ c r := hxy_ne.symm
      by_cases hyo : y ∈ outL
      · simp only [ρ, hy_ne, ↓reduceDIte, hyo]; omega
      · have hyi : y ∉ inL := fun h => not_adj_symm_of_isOrientation hO hxy (Finset.mem_filter.mp h).2
        have hyC : y ∈ C := by
          by_contra hnotC
          have hl : y ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnotC; exact hnotC
          exact hyo (Finset.mem_filter.mpr ⟨hl, hxy⟩)
        let u := eC.symm ⟨y, hyC⟩
        have hcu : c u = y := congrArg Subtype.val (eC.apply_symm_apply ⟨y, hyC⟩)
        have hcorey : coreOf y = u := by simp [coreOf, hyC, u]
        have hne : coreOf y ≠ r := by rw [hcorey]; intro h; exact hy_ne (hcu ▸ congrArg c h)
        have hru : T0.Adj r u := by change T.Adj (c r) (c u); rwa [hcu]
        have hbr : ∀ h : coreOf y ≠ r, branchOf (coreOf y) h = u := fun h =>
          hbranch_uniq _ h u hru (by rw [hcorey]; exact mem_subTree.mpr ⟨SimpleGraph.Walk.nil, by simp [T0.ne_of_adj hru]⟩)
        have hd : D.Adj (c r) (c u) := by rw [hcu]; exact hxy
        dsimp only [ρ]
        rw [dif_neg hy_ne, dif_neg hyo, dif_neg hyi, hbr hne, if_pos hd]
        omega
    · rintro rfl
      have hx_ne : x ≠ c r := hxy_ne
      have hxo : x ∉ outL := fun h => not_adj_symm_of_isOrientation hO hxy (Finset.mem_filter.mp h).2
      by_cases hxi : x ∈ inL
      · dsimp only [ρ]; rw [dif_neg hx_ne, dif_neg hxo, dif_pos hxi]; omega
      · have hxC : x ∈ C := by
          by_contra hnotC
          have hl : x ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnotC; exact hnotC
          exact hxi (Finset.mem_filter.mpr ⟨hl, hxy⟩)
        let u := eC.symm ⟨x, hxC⟩
        have hcu : c u = x := congrArg Subtype.val (eC.apply_symm_apply ⟨x, hxC⟩)
        have hcorex : coreOf x = u := by simp [coreOf, hxC, u]
        have hne : coreOf x ≠ r := by rw [hcorex]; intro h; exact hx_ne (hcu ▸ congrArg c h)
        have hru : T0.Adj r u := by change T.Adj (c r) (c u); rw [hcu]; exact hTxy.symm
        have hbr : ∀ h : coreOf x ≠ r, branchOf (coreOf x) h = u := fun h =>
          hbranch_uniq _ h u hru (by rw [hcorex]; exact mem_subTree.mpr ⟨SimpleGraph.Walk.nil, by simp [T0.ne_of_adj hru]⟩)
        have hnd : ¬ D.Adj (c r) (c u) := by
          rw [hcu]; exact not_adj_symm_of_isOrientation hO hxy
        dsimp only [ρ]
        rw [dif_neg hx_ne, dif_neg hxo, dif_neg hxi, hbr hne, if_neg hnd]
        omega
    · intro hxr hyr
      -- Neither x nor y is c r; neither can be in outL or inL (since leaves only attach to their unique parent!)
      have hxo : x ∉ outL := fun h => by
        have hl := (Finset.mem_filter.mp h).1
        have := (huniq x hl).unique hTxy (hO.1 _ _ (Finset.mem_filter.mp h).2).symm
        exact hyr this
      have hxi : x ∉ inL := fun h => by
        have hl := (Finset.mem_filter.mp h).1
        have := (huniq x hl).unique hTxy (hO.1 _ _ (Finset.mem_filter.mp h).2)
        exact hyr this
      have hyo : y ∉ outL := fun h => by
        have hl := (Finset.mem_filter.mp h).1
        have := (huniq y hl).unique hTxy.symm (hO.1 _ _ (Finset.mem_filter.mp h).2).symm
        exact hxr this
      have hyi : y ∉ inL := fun h => by
        have hl := (Finset.mem_filter.mp h).1
        have := (huniq y hl).unique hTxy.symm (hO.1 _ _ (Finset.mem_filter.mp h).2)
        exact hxr this
      have hcore_ne_x : coreOf x ≠ r := by
        intro hcr
        by_cases hxC : x ∈ C
        · exact hxr (congrArg Subtype.val ((eC.symm_apply_eq).mp (by simpa [coreOf, hxC] using hcr)))
        · have hl : x ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hxC; exact hxC
          have hadj_rx : T.Adj (c r) x := (hcore_L x hl r).mp hcr
          exact hyr ((huniq x hl).unique hTxy hadj_rx.symm)
      have hcore_ne_y : coreOf y ≠ r := by
        intro hcr
        by_cases hyC : y ∈ C
        · exact hyr (congrArg Subtype.val ((eC.symm_apply_eq).mp (by simpa [coreOf, hyC] using hcr)))
        · have hl : y ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hyC; exact hyC
          have hadj_ry : T.Adj (c r) y := (hcore_L y hl r).mp hcr
          exact hxr ((huniq y hl).unique hTxy.symm hadj_ry.symm)
      -- Show branchOf (coreOf x) = branchOf (coreOf y)
      have hbr_eq : branchOf (coreOf x) hcore_ne_x = branchOf (coreOf y) hcore_ne_y := by
        by_cases hxC : x ∈ C
        · by_cases hyC : y ∈ C
          · have hT0xy : T0.Adj (coreOf x) (coreOf y) := by
              change T.Adj (c (coreOf x)) (c (coreOf y))
              have hcx : c (coreOf x) = x := by
                simp only [coreOf, hxC, ↓reduceDIte, c]; exact congrArg Subtype.val (eC.apply_symm_apply ⟨x, hxC⟩)
              have hcy : c (coreOf y) = y := by
                simp only [coreOf, hyC, ↓reduceDIte, c]; exact congrArg Subtype.val (eC.apply_symm_apply ⟨y, hyC⟩)
              rwa [hcx, hcy]
            exact (hbranch_uniq (coreOf y) hcore_ne_y (branchOf (coreOf x) hcore_ne_x)
              (hbranch_adj (coreOf x) hcore_ne_x) (subTree_adj_closed (hbranch_mem (coreOf x) hcore_ne_x) hT0xy hcore_ne_y)).symm
          · have hl : y ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hyC; exact hyC
            have hcx : c (coreOf x) = x := by
              simp only [coreOf, hxC, ↓reduceDIte, c]; exact congrArg Subtype.val (eC.apply_symm_apply ⟨x, hxC⟩)
            have hcy_eq : coreOf y = coreOf x := (hcore_L y hl (coreOf x)).mpr (hcx.symm ▸ hTxy)
            have hmem_y : coreOf x ∈ subTree T0 r (branchOf (coreOf y) hcore_ne_y) :=
              hcy_eq ▸ hbranch_mem (coreOf y) hcore_ne_y
            exact hbranch_uniq _ hcore_ne_x _ (hbranch_adj _ hcore_ne_y) hmem_y
        · have hl : x ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hxC; exact hxC
          have hyC : y ∈ C := hpC x hl y hTxy
          have hcy : c (coreOf y) = y := by
            simp only [coreOf, hyC, ↓reduceDIte, c]; exact congrArg Subtype.val (eC.apply_symm_apply ⟨y, hyC⟩)
          have hcx_eq : coreOf x = coreOf y := (hcore_L x hl (coreOf y)).mpr (hcy.symm ▸ hTxy.symm)
          have hmem_y : coreOf x ∈ subTree T0 r (branchOf (coreOf y) hcore_ne_y) :=
            hcx_eq.symm ▸ hbranch_mem (coreOf y) hcore_ne_y
          exact hbranch_uniq _ hcore_ne_x _ (hbranch_adj _ hcore_ne_y) hmem_y
      dsimp only [ρ]
      rw [dif_neg hxr, dif_neg hxo, dif_neg hxi, dif_neg hyr, dif_neg hyo, dif_neg hyi, hbr_eq]
  -- Exact cardinality of fibers {w | coreOf w ∈ subTree T0 r u} = sz u
  have hfiber_card : ∀ u : Fin m, T0.Adj r u →
      #{w : W | ∃ hne : coreOf w ≠ r, branchOf (coreOf w) hne = u} = sz u := by
    intro u hru
    have hcomp : sz u = ∑ x ∈ subTree T0 r u, (1 + k x) :=
      compSumAux_eq_sum hT0 edges hnodup hbound hT0_adj k kList hkList m r u hru
        (le_trans (Finset.card_le_univ _) (by simp))
    rw [hcomp]
    have hset : (Finset.univ.filter fun w : W => ∃ hne : coreOf w ≠ r, branchOf (coreOf w) hne = u) =
        (subTree T0 r u).biUnion fun x => insert (c x) (L.filter fun l => T.Adj (c x) l) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro ⟨hne, hbr⟩
        refine ⟨coreOf w, hbr ▸ hbranch_mem (coreOf w) hne, ?_⟩
        by_cases hwC : w ∈ C
        · left; simp only [coreOf, hwC, ↓reduceDIte, c]
          exact (congrArg Subtype.val (eC.apply_symm_apply ⟨w, hwC⟩)).symm
        · right
          have hl : w ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwC; exact hwC
          exact ⟨hl, (hcore_L w hl (coreOf w)).mp rfl⟩
      · rintro ⟨x, hx, rfl | ⟨hl, hadj_xw⟩⟩
        · have hxr : x ≠ r := fun h => by
            subst h; obtain ⟨p, hp⟩ := mem_subTree.mp hx; exact hp (SimpleGraph.Walk.end_mem_support p)
          have hne : coreOf (c x) ≠ r := by rwa [hcore_C]
          exact ⟨hne, hbranch_uniq (coreOf (c x)) hne u hru (by rwa [hcore_C])⟩
        · have hxr : x ≠ r := fun h => by
            subst h; obtain ⟨p, hp⟩ := mem_subTree.mp hx; exact hp (SimpleGraph.Walk.end_mem_support p)
          have hcw : coreOf w = x := (hcore_L w hl x).mpr hadj_xw
          have hne : coreOf w ≠ r := by rwa [hcw]
          exact ⟨hne, hbranch_uniq (coreOf w) hne u hru (by rwa [hcw])⟩
    rw [hset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hcx_notL : c x ∉ L.filter (fun l => T.Adj (c x) l) := fun h =>
        (Finset.mem_sdiff.mp (eC x).2).2 (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hcx_notL, ← hk_eq x, Nat.add_comm]
    · intro x1 _ x2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_filter] at hw1 hw2
      rcases hw1 with rfl | ⟨hl1, ha1⟩ <;> rcases hw2 with h2 | ⟨hl2, ha2⟩
      · exact hne (eC.injective (Subtype.ext h2))
      · exact (Finset.mem_sdiff.mp (eC x1).2).2 hl2
      · exact (Finset.mem_sdiff.mp (eC x2).2).2 (by rw [← show c x2 = (eC x2).1 from rfl, ← h2]; exact hl1)
      · exact hne (eC.injective (Subtype.ext ((huniq w hl1).unique ha1.symm ha2.symm)))
  -- Helper: coreOf w ≠ r when w ≠ c r, w ∉ outL, w ∉ inL
  have hcore_ne_of_other : ∀ w : W, w ≠ c r → w ∉ outL → w ∉ inL → coreOf w ≠ r := by
    intro w hwr hwo hwi hcr
    by_cases hwC : w ∈ C
    · have h1 : eC.symm ⟨w, hwC⟩ = r := by simpa [coreOf, hwC] using hcr
      exact hwr (congrArg Subtype.val ((eC.symm_apply_eq).mp h1))
    · have hl : w ∈ L := by simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwC; exact hwC
      rcases (adj_iff_of_isOrientation hO (c r) w).mp ((hcore_L w hl r).mp hcr) with h1 | h2
      · exact hwo (Finset.mem_filter.mpr ⟨hl, h1⟩)
      · exact hwi (Finset.mem_filter.mpr ⟨hl, h2⟩)
  -- Characterize positive and negative ρ levels
  have hρ_pos_branch : ∀ (idx : ℕ) (hidx : idx < outS.length),
      (Finset.univ.filter fun w : W => ρ w = (idx + 1 : ℤ)) =
        Finset.univ.filter fun w : W => ∃ hne : coreOf w ≠ r, branchOf (coreOf w) hne = outS[idx] := by
    intro idx hidx
    have hu_mem : outS[idx] ∈ outS := List.getElem_mem hidx
    obtain ⟨hru, hdu⟩ := (houtS_mem _).mp hu_mem
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hρw
      by_cases hwr : w = c r
      · rw [(h0 w).mpr hwr] at hρw; omega
      · by_cases hwo : w ∈ outL
        · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_pos hwo] at hρw; omega
        · by_cases hwi : w ∈ inL
          · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_pos hwi] at hρw; omega
          · have hne : coreOf w ≠ r := hcore_ne_of_other w hwr hwo hwi
            dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_neg hwi] at hρw
            by_cases hd : D.Adj (c r) (c (branchOf (coreOf w) hne))
            · rw [if_pos hd] at hρw
              refine ⟨hne, ?_⟩
              have hidx_eq : outS.idxOf (branchOf (coreOf w) hne) = idx := by omega
              have hmem_br : branchOf (coreOf w) hne ∈ outS :=
                (houtS_mem _).mpr ⟨hbranch_adj _ hne, hd⟩
              have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem_br)
              simpa [hidx_eq] using this.symm
            · rw [if_neg hd] at hρw; omega
    · rintro ⟨hne, hbr⟩
      have hwr : w ≠ c r := fun h => hne (h ▸ hcore_C r)
      have hwo : w ∉ outL := fun h => hne ((hcore_L w (Finset.mem_filter.mp h).1 r).mpr (hO.1 _ _ (Finset.mem_filter.mp h).2))
      have hwi : w ∉ inL := fun h => hne ((hcore_L w (Finset.mem_filter.mp h).1 r).mpr (hO.1 _ _ (Finset.mem_filter.mp h).2).symm)
      dsimp only [ρ]
      rw [dif_neg hwr, dif_neg hwo, dif_neg hwi, hbr, if_pos hdu]
      have hidx_eq : outS.idxOf outS[idx] = idx := List.Nodup.idxOf_getElem houtS_nd idx hidx
      rw [hidx_eq]
  have hρ_neg_branch : ∀ (idx : ℕ) (hidx : idx < inS.length),
      (Finset.univ.filter fun w : W => ρ w = -((idx + 1 : ℤ))) =
        Finset.univ.filter fun w : W => ∃ hne : coreOf w ≠ r, branchOf (coreOf w) hne = inS[idx] := by
    intro idx hidx
    have hu_mem : inS[idx] ∈ inS := List.getElem_mem hidx
    obtain ⟨hru, hdu⟩ := (hinS_mem _).mp hu_mem
    have hndu : ¬ D.Adj (c r) (c inS[idx]) := not_adj_symm_of_isOrientation hO hdu
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hρw
      by_cases hwr : w = c r
      · rw [(h0 w).mpr hwr] at hρw; omega
      · by_cases hwo : w ∈ outL
        · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_pos hwo] at hρw; omega
        · by_cases hwi : w ∈ inL
          · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_pos hwi] at hρw; omega
          · have hne : coreOf w ≠ r := hcore_ne_of_other w hwr hwo hwi
            dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_neg hwi] at hρw
            by_cases hd : D.Adj (c r) (c (branchOf (coreOf w) hne))
            · rw [if_pos hd] at hρw; omega
            · rw [if_neg hd] at hρw
              refine ⟨hne, ?_⟩
              have hidx_eq : inS.idxOf (branchOf (coreOf w) hne) = idx := by omega
              have hmem_br : branchOf (coreOf w) hne ∈ inS :=
                (hinS_mem _).mpr ⟨hbranch_adj _ hne, by_contra fun h2 => hd ((hO.2 _ _ (hbranch_adj _ hne)).mpr h2)⟩
              have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem_br)
              simpa [hidx_eq] using this.symm
    · rintro ⟨hne, hbr⟩
      have hwr : w ≠ c r := fun h => hne (h ▸ hcore_C r)
      have hwo : w ∉ outL := fun h => hne ((hcore_L w (Finset.mem_filter.mp h).1 r).mpr (hO.1 _ _ (Finset.mem_filter.mp h).2))
      have hwi : w ∉ inL := fun h => hne ((hcore_L w (Finset.mem_filter.mp h).1 r).mpr (hO.1 _ _ (Finset.mem_filter.mp h).2).symm)
      dsimp only [ρ]
      rw [dif_neg hwr, dif_neg hwo, dif_neg hwi, hbr, if_neg hndu]
      have hidx_eq : inS.idxOf inS[idx] = idx := List.Nodup.idxOf_getElem hinS_nd idx hidx
      rw [hidx_eq]
  have hρ_pos_leaf : ∀ (j : ℕ) (hj : j < outL.card),
      #{w : W | ρ w = (outS.length + 1 + j : ℤ)} = 1 := by
    intro j hj
    let w0 : W := (eOutL.symm ⟨j, hj⟩).1
    have hw0_in : w0 ∈ outL := (eOutL.symm ⟨j, hj⟩).2
    have hw0_ne : w0 ≠ c r := fun h =>
      (Finset.mem_sdiff.mp (eC r).2).2 (by rw [← show c r = (eC r).1 from rfl, ← h]; exact (Finset.mem_filter.mp hw0_in).1)
    have hset : (Finset.univ.filter fun w : W => ρ w = (outS.length + 1 + j : ℤ)) = {w0} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hρw
        by_cases hwr : w = c r
        · rw [(h0 w).mpr hwr] at hρw; omega
        · by_cases hwo : w ∈ outL
          · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_pos hwo] at hρw
            have heq : (eOutL ⟨w, hwo⟩).1 = j := by omega
            have hfin : eOutL ⟨w, hwo⟩ = ⟨j, hj⟩ := Fin.ext heq
            have hsub : (⟨w, hwo⟩ : outL) = eOutL.symm ⟨j, hj⟩ := (eOutL.eq_symm_apply).mpr hfin
            exact congrArg Subtype.val hsub
          · by_cases hwi : w ∈ inL
            · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_pos hwi] at hρw; omega
            · have hne : coreOf w ≠ r := hcore_ne_of_other w hwr hwo hwi
              dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_neg hwi] at hρw
              by_cases hd : D.Adj (c r) (c (branchOf (coreOf w) hne))
              · rw [if_pos hd] at hρw
                have hlt : outS.idxOf (branchOf (coreOf w) hne) < outS.length :=
                  List.idxOf_lt_length_of_mem ((houtS_mem _).mpr ⟨hbranch_adj _ hne, hd⟩)
                omega
              · rw [if_neg hd] at hρw; omega
      · rintro rfl
        dsimp only [ρ]
        rw [dif_neg hw0_ne, dif_pos hw0_in]
        have : eOutL ⟨w0, hw0_in⟩ = ⟨j, hj⟩ := eOutL.apply_symm_apply ⟨j, hj⟩
        rw [this]
    change (Finset.univ.filter fun w : W => ρ w = (outS.length + 1 + j : ℤ)).card = 1
    rw [hset, Finset.card_singleton]
  have hρ_neg_leaf : ∀ (j : ℕ) (hj : j < inL.card),
      #{w : W | ρ w = -((inS.length + 1 + j : ℤ))} = 1 := by
    intro j hj
    let w0 : W := (eInL.symm ⟨j, hj⟩).1
    have hw0_in : w0 ∈ inL := (eInL.symm ⟨j, hj⟩).2
    have hw0_ne : w0 ≠ c r := fun h =>
      (Finset.mem_sdiff.mp (eC r).2).2 (by rw [← show c r = (eC r).1 from rfl, ← h]; exact (Finset.mem_filter.mp hw0_in).1)
    have hw0_no : w0 ∉ outL := fun h => houtL_inL_disj w0 ⟨h, hw0_in⟩
    have hset : (Finset.univ.filter fun w : W => ρ w = -((inS.length + 1 + j : ℤ))) = {w0} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hρw
        by_cases hwr : w = c r
        · rw [(h0 w).mpr hwr] at hρw; omega
        · by_cases hwo : w ∈ outL
          · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_pos hwo] at hρw; omega
          · by_cases hwi : w ∈ inL
            · dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_pos hwi] at hρw
              have heq : (eInL ⟨w, hwi⟩).1 = j := by omega
              have hfin : eInL ⟨w, hwi⟩ = ⟨j, hj⟩ := Fin.ext heq
              have hsub : (⟨w, hwi⟩ : inL) = eInL.symm ⟨j, hj⟩ := (eInL.eq_symm_apply).mpr hfin
              exact congrArg Subtype.val hsub
            · have hne : coreOf w ≠ r := hcore_ne_of_other w hwr hwo hwi
              dsimp only [ρ] at hρw; rw [dif_neg hwr, dif_neg hwo, dif_neg hwi] at hρw
              by_cases hd : D.Adj (c r) (c (branchOf (coreOf w) hne))
              · rw [if_pos hd] at hρw; omega
              · rw [if_neg hd] at hρw
                have hlt : inS.idxOf (branchOf (coreOf w) hne) < inS.length :=
                  List.idxOf_lt_length_of_mem ((hinS_mem _).mpr ⟨hbranch_adj _ hne,
                    by_contra fun h2 => hd ((hO.2 _ _ (hbranch_adj _ hne)).mpr h2)⟩)
                omega
      · rintro rfl
        dsimp only [ρ]
        rw [dif_neg hw0_ne, dif_neg hw0_no, dif_pos hw0_in]
        have : eInL ⟨w0, hw0_in⟩ = ⟨j, hj⟩ := eInL.apply_symm_apply ⟨j, hj⟩
        rw [this]
    change (Finset.univ.filter fun w : W => ρ w = -((inS.length + 1 + j : ℤ))).card = 1
    rw [hset, Finset.card_singleton]
  have hρ_upper : ∀ w : W, ρ w ≤ ((outS.length + outL.card : ℕ) : ℤ) := by
    intro w
    by_cases h1 : w = c r
    · rw [(h0 w).mpr h1]; omega
    · by_cases h2 : w ∈ outL
      · dsimp only [ρ]; rw [dif_neg h1, dif_pos h2]; have := (eOutL ⟨w, h2⟩).2; omega
      · by_cases h3 : w ∈ inL
        · dsimp only [ρ]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; omega
        · have hne : coreOf w ≠ r := hcore_ne_of_other w h1 h2 h3
          dsimp only [ρ]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
          by_cases h4 : D.Adj (c r) (c (branchOf (coreOf w) hne))
          · rw [if_pos h4]
            have hlt : outS.idxOf (branchOf (coreOf w) hne) < outS.length :=
              List.idxOf_lt_length_of_mem ((houtS_mem _).mpr ⟨hbranch_adj _ hne, h4⟩)
            omega
          · rw [if_neg h4]; omega
  have hρ_lower : ∀ w : W, -(((inS.length + inL.card : ℕ) : ℤ)) ≤ ρ w := by
    intro w
    by_cases h1 : w = c r
    · rw [(h0 w).mpr h1]; omega
    · by_cases h2 : w ∈ outL
      · dsimp only [ρ]; rw [dif_neg h1, dif_pos h2]; omega
      · by_cases h3 : w ∈ inL
        · dsimp only [ρ]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; have := (eInL ⟨w, h3⟩).2; omega
        · have hne : coreOf w ≠ r := hcore_ne_of_other w h1 h2 h3
          dsimp only [ρ]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
          by_cases h4 : D.Adj (c r) (c (branchOf (coreOf w) hne))
          · rw [if_pos h4]; omega
          · rw [if_neg h4]
            have hlt : inS.idxOf (branchOf (coreOf w) hne) < inS.length :=
              List.idxOf_lt_length_of_mem ((hinS_mem _).mpr ⟨hbranch_adj _ hne,
                by_contra fun h2 => h4 ((hO.2 _ _ (hbranch_adj _ hne)).mpr h2)⟩)
            omega
  -- Sum of fiber cards for 1..k
  have hsum_pos_lt : ∀ k : ℕ, #{w : W | 0 < ρ w ∧ ρ w < (k + 1 : ℤ)} =
      ∑ j ∈ Finset.range k, #{w : W | ρ w = (j + 1 : ℤ)} := by
    intro k
    have hset : (Finset.univ.filter fun w : W => 0 < ρ w ∧ ρ w < (k + 1 : ℤ)) =
        (Finset.range k).biUnion fun j => Finset.univ.filter fun w : W => ρ w = (j + 1 : ℤ) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨hpos, hlt⟩
        exact ⟨(ρ w - 1).toNat, by omega, by omega⟩
      · rintro ⟨j, hj, heq⟩; omega
    change (Finset.univ.filter fun w : W => 0 < ρ w ∧ ρ w < (k + 1 : ℤ)).card = _
    rw [hset, Finset.card_biUnion]
    intro a _ b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro w _ h1 h2; omega
  have hsum_neg_gt : ∀ k : ℕ, #{w : W | -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0} =
      ∑ j ∈ Finset.range k, #{w : W | ρ w = -((j + 1 : ℤ))} := by
    intro k
    have hset : (Finset.univ.filter fun w : W => -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0) =
        (Finset.range k).biUnion fun j => Finset.univ.filter fun w : W => ρ w = -((j + 1 : ℤ)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨hgt, hneg⟩
        exact ⟨(-ρ w - 1).toNat, by omega, by omega⟩
      · rintro ⟨j, hj, heq⟩; omega
    change (Finset.univ.filter fun w : W => -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0).card = _
    rw [hset, Finset.card_biUnion]
    intro a _ b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro w _ h1 h2; omega
  have hsum_outS_take : ∀ k ≤ outS.length,
      (∑ j ∈ Finset.range k, #{w : W | ρ w = (j + 1 : ℤ)}) =
        ((sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1).take k).sum := by
    intro k hk
    rw [← houtS_map]
    have h1 : ∑ j ∈ Finset.range k, #{w : W | ρ w = (j + 1 : ℤ)} =
        ∑ j ∈ Finset.range k, (outS.map sz).getD j 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < outS.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      rw [hρ_pos_branch j hj', hfiber_card _ ((houtS_mem _).mp (List.getElem_mem hj')).1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj')]
    rw [h1]
    have htake : ∀ (l : List ℕ) (k : ℕ), k ≤ l.length →
        (∑ j ∈ Finset.range k, l.getD j 0) = (l.take k).sum := by
      intro l k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk'
        have hlt : k < l.length := by omega
        rw [Finset.sum_range_succ, ih (by omega), List.take_add_one, List.sum_append,
          List.getElem?_eq_getElem hlt]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact htake (outS.map sz) k (by simpa using hk)
  have hsum_inS_take : ∀ k ≤ inS.length,
      (∑ j ∈ Finset.range k, #{w : W | ρ w = -((j + 1 : ℤ))}) =
        ((sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2).take k).sum := by
    intro k hk
    rw [← hinS_map]
    have h1 : ∑ j ∈ Finset.range k, #{w : W | ρ w = -((j + 1 : ℤ))} =
        ∑ j ∈ Finset.range k, (inS.map sz).getD j 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < inS.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      rw [hρ_neg_branch j hj', hfiber_card _ ((hinS_mem _).mp (List.getElem_mem hj')).1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj')]
    rw [h1]
    have htake : ∀ (l : List ℕ) (k : ℕ), k ≤ l.length →
        (∑ j ∈ Finset.range k, l.getD j 0) = (l.take k).sum := by
      intro l k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk'
        have hlt : k < l.length := by omega
        rw [Finset.sum_range_succ, ih (by omega), List.take_add_one, List.sum_append,
          List.getElem?_eq_getElem hlt]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact htake (inS.map sz) k (by simpa using hk)
  have houtS_total : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1).sum =
      listSum (splitBasesList (precompNbrs m edges kList r.1) mask).1 := by
    rw [listSum_eq_sum, (sortDesc_perm _).sum_eq]
  have hinS_total : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2).sum =
      listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 := by
    rw [listSum_eq_sum, (sortDesc_perm _).sum_eq]
  have hindeg : max (reqCap (splitBasesList (precompNbrs m edges kList r.1) mask).2)
      (listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 + inL.card) ≤ #{u | G.Adj u v} := by
    have hsum_deg := outdeg_add_indeg hG v
    rw [hV] at hsum_deg
    have hhi' : #{u | G.Adj v u} ≤ (2 * n - 3) -
      max (reqCap (splitBasesList (precompNbrs m edges kList r.1) mask).2)
        (listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 + inL.card) := hhi
    omega
  -- Verify hcap for all i : ℤ
  apply embeds_of_split ih hW hD hG (c r) v ρ h0 hadj_ρ
  intro i
  constructor
  · intro hi
    let k := (i - 1).toNat
    have hik : i = (k + 1 : ℤ) := by omega
    rw [hik]
    have hle_eq : #{w : W | 0 < ρ w ∧ ρ w ≤ (k + 1 : ℤ)} =
        #{w : W | 0 < ρ w ∧ ρ w < (k + 1 : ℤ)} + #{w : W | ρ w = (k + 1 : ℤ)} := by
      have hu : (Finset.univ.filter fun w : W => 0 < ρ w ∧ ρ w ≤ (k + 1 : ℤ)) =
          (Finset.univ.filter fun w : W => 0 < ρ w ∧ ρ w < (k + 1 : ℤ)) ∪
          (Finset.univ.filter fun w : W => ρ w = (k + 1 : ℤ)) := by
        ext w; simp; omega
      rw [hu, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro w _ h1 h2; omega
    by_cases hk1 : k < outS.length
    · have hcard_eq : #{w : W | ρ w = (k + 1 : ℤ)} =
          (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1)[k]'(by
            rw [← houtS_map, List.length_map]; exact hk1) := by
        rw [hρ_pos_branch k hk1, hfiber_card _ ((houtS_mem _).mp (List.getElem_mem hk1)).1]
        have hlen' : k < (outS.map sz).length := by simpa using hk1
        have h1 : (outS.map sz)[k]'hlen' = sz outS[k] := by simp
        rw [← h1]
        simp only [houtS_map]
      have hterm := reqCap_ge_term (splitBasesList (precompNbrs m edges kList r.1) mask).1 k
        (by rw [← houtS_map, List.length_map]; exact hk1)
      have hsum_le : ((sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1).take k).sum +
          (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1)[k]'(by
            rw [← houtS_map, List.length_map]; exact hk1) ≤
          listSum (splitBasesList (precompNbrs m edges kList r.1) mask).1 := by
        rw [← houtS_total]
        have htake_le : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1).take (k + 1) <+:
            sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1 := List.take_prefix _ _
        have hlen' : k < (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1).length := by
          rw [← houtS_map, List.length_map]; exact hk1
        rw [List.take_add_one, List.getElem?_eq_getElem hlen'] at htake_le
        obtain ⟨t, ht⟩ := htake_le
        have hsum_eq := congrArg List.sum ht
        simp only [Option.toList_some, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hsum_eq
        omega
      rw [hle_eq, hsum_pos_lt k, hsum_outS_take k (le_of_lt hk1), hcard_eq]
      have hreq_sum := reqCap_ge_sum (splitBasesList (precompNbrs m edges kList r.1) mask).1
      omega
    · by_cases hk2 : k < outS.length + outL.card
      · have hcard1 : #{w : W | ρ w = (k + 1 : ℤ)} = 1 := by
          have hk' : (k : ℤ) + 1 = (outS.length : ℤ) + 1 + ((k - outS.length : ℕ) : ℤ) := by omega
          have h1 := hρ_pos_leaf (k - outS.length) (by omega)
          rwa [← hk'] at h1
        have hlt_le : #{w : W | 0 < ρ w ∧ ρ w < (k + 1 : ℤ)} ≤
            listSum (splitBasesList (precompNbrs m edges kList r.1) mask).1 + (k - outS.length) := by
          rw [hsum_pos_lt k]
          have hsplit : Finset.range k = Finset.range outS.length ∪ Finset.Ico outS.length k := by
            ext x; simp; omega
          rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega)]
          rw [hsum_outS_take outS.length le_rfl]
          have htake_all : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1).take outS.length =
              sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1 :=
            List.take_of_length_le (by rw [← houtS_map, List.length_map])
          rw [htake_all, houtS_total]
          have hico : ∑ j ∈ Finset.Ico outS.length k, #{w : W | ρ w = (j + 1 : ℤ)} = k - outS.length := by
            have h1 : ∀ j ∈ Finset.Ico outS.length k, #{w : W | ρ w = (j + 1 : ℤ)} = 1 := by
              intro j hj
              simp only [Finset.mem_Ico] at hj
              have hj' : (j : ℤ) + 1 = (outS.length : ℤ) + 1 + ((j - outS.length : ℕ) : ℤ) := by omega
              have h2 := hρ_pos_leaf (j - outS.length) (by omega)
              rwa [← hj'] at h2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
          omega
        rw [hle_eq, hcard1]
        have hlo' : listSum (splitBasesList (precompNbrs m edges kList r.1) mask).1 + outL.card ≤ #{u | G.Adj v u} :=
          le_trans (le_max_right _ _) hlo
        omega
      · have hcard0 : #{w : W | ρ w = (k + 1 : ℤ)} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _; have := hρ_upper w; omega
        have hlt_le : #{w : W | 0 < ρ w ∧ ρ w < (k + 1 : ℤ)} ≤
            listSum (splitBasesList (precompNbrs m edges kList r.1) mask).1 + outL.card := by
          have hsub : (Finset.univ.filter fun w : W => 0 < ρ w ∧ ρ w < (k + 1 : ℤ)) ⊆
              Finset.univ.filter fun w : W => 0 < ρ w ∧ ρ w < (((outS.length + outL.card : ℕ) : ℤ) + 1) := by
            intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨hw.1, by have := hρ_upper w; omega⟩
          refine le_trans (Finset.card_le_card hsub) ?_
          rw [hsum_pos_lt (outS.length + outL.card)]
          have hsplit : Finset.range (outS.length + outL.card) =
              Finset.range outS.length ∪ Finset.Ico outS.length (outS.length + outL.card) := by
            ext x; simp; omega
          rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega)]
          rw [hsum_outS_take outS.length le_rfl]
          have htake_all : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1).take outS.length =
              sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).1 :=
            List.take_of_length_le (by rw [← houtS_map, List.length_map])
          rw [htake_all, houtS_total]
          have hico : ∑ j ∈ Finset.Ico outS.length (outS.length + outL.card), #{w : W | ρ w = (j + 1 : ℤ)} = outL.card := by
            have h1 : ∀ j ∈ Finset.Ico outS.length (outS.length + outL.card), #{w : W | ρ w = (j + 1 : ℤ)} = 1 := by
              intro j hj; simp only [Finset.mem_Ico] at hj
              have hj' : (j : ℤ) + 1 = (outS.length : ℤ) + 1 + ((j - outS.length : ℕ) : ℤ) := by omega
              have h2 := hρ_pos_leaf (j - outS.length) (by omega)
              rwa [← hj'] at h2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
          omega
        rw [hle_eq, hcard0]
        have hlo' : listSum (splitBasesList (precompNbrs m edges kList r.1) mask).1 + outL.card ≤ #{u | G.Adj v u} :=
          le_trans (le_max_right _ _) hlo
        omega
  · intro hi
    let k := (-i - 1).toNat
    have hik : i = -((k + 1 : ℤ)) := by omega
    rw [hik]
    have hle_eq : #{w : W | -((k + 1 : ℤ)) ≤ ρ w ∧ ρ w < 0} =
        #{w : W | -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0} + #{w : W | ρ w = -((k + 1 : ℤ))} := by
      have hu : (Finset.univ.filter fun w : W => -((k + 1 : ℤ)) ≤ ρ w ∧ ρ w < 0) =
          (Finset.univ.filter fun w : W => -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0) ∪
          (Finset.univ.filter fun w : W => ρ w = -((k + 1 : ℤ))) := by
        ext w; simp; omega
      rw [hu, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro w _ h1 h2; omega
    by_cases hk1 : k < inS.length
    · have hcard_eq : #{w : W | ρ w = -((k + 1 : ℤ))} =
          (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2)[k]'(by
            rw [← hinS_map, List.length_map]; exact hk1) := by
        rw [hρ_neg_branch k hk1, hfiber_card _ ((hinS_mem _).mp (List.getElem_mem hk1)).1]
        have hlen' : k < (inS.map sz).length := by simpa using hk1
        have h1 : (inS.map sz)[k]'hlen' = sz inS[k] := by simp
        rw [← h1]
        simp only [hinS_map]
      have hterm := reqCap_ge_term (splitBasesList (precompNbrs m edges kList r.1) mask).2 k
        (by rw [← hinS_map, List.length_map]; exact hk1)
      have hsum_le : ((sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2).take k).sum +
          (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2)[k]'(by
            rw [← hinS_map, List.length_map]; exact hk1) ≤
          listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 := by
        rw [← hinS_total]
        have htake_le : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2).take (k + 1) <+:
            sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2 := List.take_prefix _ _
        have hlen' : k < (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2).length := by
          rw [← hinS_map, List.length_map]; exact hk1
        rw [List.take_add_one, List.getElem?_eq_getElem hlen'] at htake_le
        obtain ⟨t, ht⟩ := htake_le
        have hsum_eq := congrArg List.sum ht
        simp only [Option.toList_some, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hsum_eq
        omega
      rw [hle_eq, hsum_neg_gt k, hsum_inS_take k (le_of_lt hk1), hcard_eq]
      have hreq_sum := reqCap_ge_sum (splitBasesList (precompNbrs m edges kList r.1) mask).2
      omega
    · by_cases hk2 : k < inS.length + inL.card
      · have hcard1 : #{w : W | ρ w = -((k + 1 : ℤ))} = 1 := by
          have hk' : -((k : ℤ) + 1) = -((inS.length : ℤ) + 1 + ((k - inS.length : ℕ) : ℤ)) := by omega
          have h1 := hρ_neg_leaf (k - inS.length) (by omega)
          rwa [← hk'] at h1
        have hlt_le : #{w : W | -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0} ≤
            listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 + (k - inS.length) := by
          rw [hsum_neg_gt k]
          have hsplit : Finset.range k = Finset.range inS.length ∪ Finset.Ico inS.length k := by
            ext x; simp; omega
          rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega)]
          rw [hsum_inS_take inS.length le_rfl]
          have htake_all : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2).take inS.length =
              sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2 :=
            List.take_of_length_le (by rw [← hinS_map, List.length_map])
          rw [htake_all, hinS_total]
          have hico : ∑ j ∈ Finset.Ico inS.length k, #{w : W | ρ w = -((j + 1 : ℤ))} = k - inS.length := by
            have h1 : ∀ j ∈ Finset.Ico inS.length k, #{w : W | ρ w = -((j + 1 : ℤ))} = 1 := by
              intro j hj; simp only [Finset.mem_Ico] at hj
              have hj' : -((j : ℤ) + 1) = -((inS.length : ℤ) + 1 + ((j - inS.length : ℕ) : ℤ)) := by omega
              have h2 := hρ_neg_leaf (j - inS.length) (by omega)
              rwa [← hj'] at h2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
          omega
        rw [hle_eq, hcard1]
        have hindeg' : listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 + inL.card ≤ #{u | G.Adj u v} :=
          le_trans (le_max_right _ _) hindeg
        omega
      · have hcard0 : #{w : W | ρ w = -((k + 1 : ℤ))} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _; have := hρ_lower w; omega
        have hlt_le : #{w : W | -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0} ≤
            listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 + inL.card := by
          have hsub : (Finset.univ.filter fun w : W => -((k + 1 : ℤ)) < ρ w ∧ ρ w < 0) ⊆
              Finset.univ.filter fun w : W => -((((inS.length + inL.card : ℕ) : ℤ) + 1)) < ρ w ∧ ρ w < 0 := by
            intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨by have := hρ_lower w; omega, hw.2⟩
          refine le_trans (Finset.card_le_card hsub) ?_
          rw [hsum_neg_gt (inS.length + inL.card)]
          have hsplit : Finset.range (inS.length + inL.card) =
              Finset.range inS.length ∪ Finset.Ico inS.length (inS.length + inL.card) := by
            ext x; simp; omega
          rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega)]
          rw [hsum_inS_take inS.length le_rfl]
          have htake_all : (sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2).take inS.length =
              sortDesc (splitBasesList (precompNbrs m edges kList r.1) mask).2 :=
            List.take_of_length_le (by rw [← hinS_map, List.length_map])
          rw [htake_all, hinS_total]
          have hico : ∑ j ∈ Finset.Ico inS.length (inS.length + inL.card), #{w : W | ρ w = -((j + 1 : ℤ))} = inL.card := by
            have h1 : ∀ j ∈ Finset.Ico inS.length (inS.length + inL.card), #{w : W | ρ w = -((j + 1 : ℤ))} = 1 := by
              intro j hj; simp only [Finset.mem_Ico] at hj
              have hj' : -((j : ℤ) + 1) = -((inS.length : ℤ) + 1 + ((j - inS.length : ℕ) : ℤ)) := by omega
              have h2 := hρ_neg_leaf (j - inS.length) (by omega)
              rwa [← hj'] at h2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
          omega
        rw [hle_eq, hcard0]
        have hindeg' : listSum (splitBasesList (precompNbrs m edges kList r.1) mask).2 + inL.card ≤ #{u | G.Adj u v} :=
          le_trans (le_max_right _ _) hindeg
        omega

lemma solve_of_core_tree {n m : ℕ} (hn : n = 10 ∨ n = 11) (hm : m = n - 5)
    (ih : ∀ m', 2 ≤ m' → m' < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m' → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m' - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) (hLcard : L.card = 5)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (h2S : ∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
      (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u)
    (hhi : ∃ x : V, n + 1 < #{u | G.Adj x u})
    (eC : Fin m ≃ (Finset.univ \ L : Finset W))
    (edges : List (ℕ × ℕ)) (hlen : edges.length = m - 1)
    (hnodup : (edges.map fun p => s(p.1, p.2)).Nodup)
    (hbound : ∀ p ∈ edges, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2)
    (hadj : ∀ a b : Fin m, T.Adj (eC a).1 (eC b).1 ↔ edgesAdj edges a.1 b.1)
    (leaves : List ℕ)
    (hleaves : ∀ j < m, leaves.contains j = true →
      #{i : Fin m | edgesAdj edges j i.1} = 1)
    (badPairs : List (ℕ × ℕ))
    (hbad : ∀ p ∈ badPairs, (n = 10 ∧ p = (6, 15)) ∨ (n = 11 ∧ (p = (2, 13) ∨ p = (6, 17))))
    (hcheck : ∀ mask < 2 ^ (m - 1), ∀ k ∈ genK m leaves,
      let pre := (List.range m).map fun r => (precompNbrs m edges k r, k.getD r 0)
      checkOnePre n badPairs pre mask = true) :
    Embeds D G := by
  classical
  by_contra hno
  let C : Finset W := Finset.univ \ L
  obtain ⟨huniq, hpC, _⟩ := core_isTree hT hO (by omega) L hL
  let c : Fin m → W := fun i => (eC i).1
  let k : Fin m → ℕ := fun i => #{l ∈ L | T.Adj (c i) l}
  let kList : List ℕ := List.ofFn k
  have hkList : ∀ i : Fin m, kList.getD i.1 0 = k i := fun i => by
    simp [kList, List.getD_eq_getElem?_getD]
  have hk_sum : kList.sum = 5 := by
    rw [List.sum_ofFn]
    have hpart : L = Finset.univ.biUnion fun i : Fin m => L.filter fun l => T.Adj (c i) l := by
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hl
        obtain ⟨p, hlp, _⟩ := huniq l hl
        have hp : p ∈ C := hpC l hl p hlp
        refine ⟨eC.symm ⟨p, hp⟩, hl, ?_⟩
        have hcp : c (eC.symm ⟨p, hp⟩) = p := congrArg Subtype.val (eC.apply_symm_apply ⟨p, hp⟩)
        rw [hcp]; exact hlp.symm
      · rintro ⟨_, hl, _⟩; exact hl
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
        (fun i => L.filter fun l => T.Adj (c i) l) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hli hlj
      simp only [Finset.mem_filter] at hli hlj
      exact hij (eC.injective (Subtype.ext ((huniq l hli.1).unique hli.2.symm hlj.2.symm)))
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_biUnion hdisj] at hcard
    change ∑ i : Fin m, #{l ∈ L | T.Adj (c i) l} = 5
    omega
  have hk_leaf : ∀ j, j < m → leaves.contains j = true → 1 ≤ kList[j]! := by
    intro j hj hlj
    have hget : kList[j]! = k ⟨j, hj⟩ := by
      simp [kList, hj]
    rw [hget]
    by_contra h0
    have hk0 : #{l ∈ L | T.Adj (c ⟨j, hj⟩) l} = 0 := by dsimp only [k] at h0; omega
    have hdeg1 : #{z : W | D.Adj (c ⟨j, hj⟩) z ∨ D.Adj z (c ⟨j, hj⟩)} = 1 := by
      have hset : (Finset.univ.filter fun z : W => D.Adj (c ⟨j, hj⟩) z ∨ D.Adj z (c ⟨j, hj⟩)) =
          (Finset.univ.filter fun i : Fin m => edgesAdj edges j i.1).image c := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ← adj_iff_of_isOrientation hO]
        constructor
        · intro hz
          by_cases hzL : z ∈ L
          · exfalso
            have : z ∈ L.filter fun l => T.Adj (c ⟨j, hj⟩) l := Finset.mem_filter.mpr ⟨hzL, hz⟩
            have := Finset.card_pos.mpr ⟨z, this⟩
            omega
          · have hzC : z ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzL⟩
            refine ⟨eC.symm ⟨z, hzC⟩, ?_, congrArg Subtype.val (eC.apply_symm_apply ⟨z, hzC⟩)⟩
            have hcz : (eC (eC.symm ⟨z, hzC⟩)).1 = z := congrArg Subtype.val (eC.apply_symm_apply ⟨z, hzC⟩)
            exact (hadj ⟨j, hj⟩ (eC.symm ⟨z, hzC⟩)).mp (by rw [hcz]; exact hz)
        · rintro ⟨i, hi, rfl⟩
          exact (hadj ⟨j, hj⟩ i).mpr hi
      rw [hset, Finset.card_image_of_injective _ (fun a b h => eC.injective (Subtype.ext h))]
      exact hleaves j hj hlj
    have hmemL : c ⟨j, hj⟩ ∈ L := (hL _).mpr hdeg1
    exact (Finset.mem_sdiff.mp (eC ⟨j, hj⟩).2).2 hmemL
  have hkList_mem : kList ∈ genK m leaves :=
    mem_genK m leaves kList (by omega) (by simp [kList]) hk_sum hk_leaf
  -- Build orientation bitmask for edges
  let mask : ℕ := ∑ idx : Fin edges.length,
    if D.Adj (c ⟨edges[idx.1].1, (hbound _ (List.getElem_mem idx.2)).1⟩)
             (c ⟨edges[idx.1].2, (hbound _ (List.getElem_mem idx.2)).2.1⟩)
    then 0 else 2 ^ idx.1
  have hmask_lt : mask < 2 ^ (m - 1) := by
    have hle : mask ≤ ∑ idx : Fin edges.length, 2 ^ idx.1 :=
      Finset.sum_le_sum fun idx _ => by split_ifs; exact Nat.zero_le _; exact le_rfl
    have hgeom : ∀ k : ℕ, ∑ idx : Fin k, 2 ^ idx.1 + 1 = 2 ^ k := by
      intro k'
      induction k' with
      | zero => simp
      | succ k' ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [Nat.pow_succ]; omega
    have h1 : (∑ idx : Fin edges.length, 2 ^ idx.1) + 1 = 2 ^ (m - 1) := by
      rw [← hlen]; exact hgeom edges.length
    exact Nat.lt_of_le_of_lt hle (by omega)
  have hmask_bit : ∀ idx (hidx : idx < edges.length),
      (((mask >>> idx) &&& 1) == 0) = true ↔
        D.Adj (c ⟨edges[idx].1, (hbound _ (List.getElem_mem hidx)).1⟩)
              (c ⟨edges[idx].2, (hbound _ (List.getElem_mem hidx)).2.1⟩) := by
    intro idx hidx
    have htest : Nat.testBit mask idx =
        !decide (D.Adj (c ⟨edges[idx].1, (hbound _ (List.getElem_mem hidx)).1⟩)
                       (c ⟨edges[idx].2, (hbound _ (List.getElem_mem hidx)).2.1⟩)) := by
      have hgen : ∀ (N : ℕ) (f : Fin N → Bool) (i : ℕ) (hi : i < N),
          Nat.testBit (∑ j : Fin N, if f j then 2 ^ j.1 else 0) i = f ⟨i, hi⟩ := by
        intro N
        induction N with
        | zero => intro _ _ hi; omega
        | succ N ih =>
          intro f i hi
          rw [Fin.sum_univ_castSucc]
          have hlt : ∑ j : Fin N, (if f j.castSucc then 2 ^ j.1 else 0) < 2 ^ N := by
            have hle' : ∑ j : Fin N, (if f j.castSucc then 2 ^ j.1 else 0) ≤ ∑ j : Fin N, 2 ^ j.1 :=
              Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
            have hgeom : ∀ k : ℕ, ∑ j : Fin k, 2 ^ j.1 + 1 = 2 ^ k := by
              intro k'; induction k' with
              | zero => simp
              | succ k' ih' => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [Nat.pow_succ]; omega
            have h1 := hgeom N; exact Nat.lt_of_le_of_lt hle' (by omega)
          simp only [Fin.val_castSucc, Fin.val_last]
          by_cases hlast : i = N
          · subst hlast
            rw [show (⟨i, hi⟩ : Fin (i + 1)) = Fin.last i from rfl]
            cases hf : f (Fin.last i)
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              exact Nat.testBit_eq_false_of_lt hlt
            · simp only [↓reduceIte]
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos i),
                Nat.div_eq_of_lt hlt]
              rfl
          · have hi' : i < N := by omega
            cases hf : f (Fin.last N)
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              simpa using ih (fun j => f j.castSucc) i hi'
            · simp only [↓reduceIte]
              have hdiv : 2 ^ i ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega)
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_of_dvd_left hdiv]
              have hpow : 2 ^ N / 2 ^ i = 2 * 2 ^ (N - i - 1) := by
                have h1 : 2 ^ N = 2 ^ i * (2 * 2 ^ (N - i - 1)) := by
                  rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                rw [h1, Nat.mul_div_right _ (Nat.two_pow_pos i)]
              rw [hpow]
              have hmod : ((∑ j : Fin N, if f j.castSucc = true then 2 ^ j.1 else 0) / 2 ^ i +
                  2 * 2 ^ (N - i - 1)) % 2 =
                  ((∑ j : Fin N, if f j.castSucc = true then 2 ^ j.1 else 0) / 2 ^ i) % 2 := by omega
              rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq]
              simpa using ih (fun j => f j.castSucc) i hi'
      have heq_mask : mask = ∑ j : Fin edges.length,
          if !decide (D.Adj (c ⟨edges[j.1].1, (hbound _ (List.getElem_mem j.2)).1⟩)
                            (c ⟨edges[j.1].2, (hbound _ (List.getElem_mem j.2)).2.1⟩))
          then 2 ^ j.1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : D.Adj (c ⟨edges[j.1].1, (hbound _ (List.getElem_mem j.2)).1⟩)
                           (c ⟨edges[j.1].2, (hbound _ (List.getElem_mem j.2)).2.1⟩) <;> simp [h]
      rw [heq_mask]
      exact hgen edges.length _ idx hidx
    have hbit : (((mask >>> idx) &&& 1) == 0) = !Nat.testBit mask idx := by
      have h01 : ((mask >>> idx) &&& 1) = 0 ∨ ((mask >>> idx) &&& 1) = 1 := by
        rw [Nat.and_one_is_mod]; exact Nat.mod_two_eq_zero_or_one _
      rcases h01 with h | h
      · have h' : 1 &&& (mask >>> idx) = 0 := by rw [Nat.and_comm]; exact h
        simp [Nat.testBit, h, h']
      · have h' : 1 &&& (mask >>> idx) = 1 := by rw [Nat.and_comm]; exact h
        simp [Nat.testBit, h, h']
    rw [hbit, htest, Bool.not_not, decide_eq_true_iff]
  -- Extract checkOnePre = true for (kList, mask)
  have hchk := hcheck mask hmask_lt kList hkList_mem
  dsimp only [checkOnePre] at hchk
  rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hokPairs, hokTriples⟩
  -- Helper: if r : Fin m covers d = #{u | G.Adj v u}, contradiction with hno!
  have hnot_cov : ∀ (v : V) (r : Fin m),
      let (outB, inB) := splitBasesList (precompNbrs m edges kList r.1) mask
      let kp := #{l ∈ L | D.Adj (c r) l}
      let km := #{l ∈ L | D.Adj l (c r)}
      let lo := max (reqCap outB) (listSum outB + kp)
      let hi := (2 * n - 3) - max (reqCap inB) (listSum inB + km)
      ¬ (lo ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ hi) := by
    intro v r ⟨h1, h2⟩
    exact hno (embeds_of_core_window (by omega) hm ih hW hD hT hO L hL hLcard hV hG eC
      edges hnodup hbound hadj k kList hkList (fun _ => rfl) mask hmask_bit r v
      (by have := outdeg_ge_two (by omega) hV hG h2S v; omega) h1 h2)
  have hkp_add_km : ∀ r : Fin m, #{l ∈ L | D.Adj (c r) l} + #{l ∈ L | D.Adj l (c r)} = k r := by
    intro r
    have hdisj : Disjoint (L.filter fun l => D.Adj (c r) l) (L.filter fun l => D.Adj l (c r)) := by
      rw [Finset.disjoint_filter]
      intro l _ h1 h2; exact not_adj_symm_of_isOrientation hO h1 h2
    have hunion : (L.filter fun l => D.Adj (c r) l) ∪ (L.filter fun l => D.Adj l (c r)) =
        L.filter fun l => T.Adj (c r) l := by
      ext l; simp only [Finset.mem_union, Finset.mem_filter, adj_iff_of_isOrientation hO]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Pick y (low outdeg) and x (high outdeg)
  obtain ⟨y, hy⟩ := exists_low_outdeg (by omega) hV hG
  obtain ⟨x, hx⟩ := hhi
  have hy_lo : 2 ≤ #{u | G.Adj y u} := outdeg_ge_two (by omega) hV hG h2S y
  have hx_hi : #{u | G.Adj x u} ≤ 2 * n - 5 := outdeg_le (by omega) hV hG h2S x
  -- Show (d(y), d(x)) must be in badPairs
  have hxy_bad : (#{u | G.Adj y u}, #{u | G.Adj x u}) ∈ badPairs := by
    rw [List.all_eq_true] at hokPairs
    have h1 := hokPairs #{u | G.Adj y u} (by rw [List.mem_range'_1]; omega)
    rw [List.all_eq_true] at h1
    have h2 := h1 #{u | G.Adj x u} (by rw [List.mem_range'_1]; omega)
    by_contra hnotbad
    have hnc : badPairs.contains (#{u | G.Adj y u}, #{u | G.Adj x u}) = false := by
      rw [List.contains_eq_mem]; simpa using hnotbad
    simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_map, List.mem_range] at h2
    rcases h2 with ⟨rIvs, ⟨⟨nbrs, kr⟩, ⟨r, hr, heq1⟩, rfl⟩, hall_ivs⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
    rw [List.all_eq_true] at hall_ivs
    have hkr : kList.getD r 0 = k ⟨r, hr⟩ := hkList ⟨r, hr⟩
    have hkp_le : #{l ∈ L | D.Adj (c ⟨r, hr⟩) l} ≤ k ⟨r, hr⟩ := by have := hkp_add_km ⟨r, hr⟩; omega
    have hkm_eq : k ⟨r, hr⟩ - #{l ∈ L | D.Adj (c ⟨r, hr⟩) l} = #{l ∈ L | D.Adj l (c ⟨r, hr⟩)} := by
      have := hkp_add_km ⟨r, hr⟩; omega
    have hiv_mem : (max (reqCap (splitBasesList (precompNbrs m edges kList r) mask).1)
        (listSum (splitBasesList (precompNbrs m edges kList r) mask).1 + #{l ∈ L | D.Adj (c ⟨r, hr⟩) l}),
        (2 * n - 3) - max (reqCap (splitBasesList (precompNbrs m edges kList r) mask).2)
        (listSum (splitBasesList (precompNbrs m edges kList r) mask).2 + #{l ∈ L | D.Adj l (c ⟨r, hr⟩)})) ∈
        ivsForR n (precompNbrs m edges kList r) mask (kList.getD r 0) := by
      simp only [ivsForR, List.mem_map, List.mem_range]
      refine ⟨#{l ∈ L | D.Adj (c ⟨r, hr⟩) l}, by omega, ?_⟩
      rw [hkr, hkm_eq]
    have hcov := hall_ivs _ hiv_mem
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with hcy | hcx
    · exact hnot_cov y ⟨r, hr⟩ hcy
    · exact hnot_cov x ⟨r, hr⟩ hcx
  -- Show every v : V has d(v) = d(y) ∨ d(v) = d(x)
  have hbi : ∀ v : V, #{u | G.Adj v u} = #{u | G.Adj y u} ∨ #{u | G.Adj v u} = #{u | G.Adj x u} := by
    intro v
    by_contra hne
    push Not at hne
    have hv_lo : 2 ≤ #{u | G.Adj v u} := outdeg_ge_two (by omega) hV hG h2S v
    have hv_hi : #{u | G.Adj v u} ≤ 2 * n - 5 := outdeg_le (by omega) hV hG h2S v
    rw [List.all_eq_true] at hokTriples
    have h1 := hokTriples (#{u | G.Adj y u}, #{u | G.Adj x u}) hxy_bad
    rw [List.all_eq_true] at h1
    have h2 := h1 #{u | G.Adj v u} (by rw [List.mem_range'_1]; omega)
    have hne' : (#{u | G.Adj v u} == #{u | G.Adj y u} || #{u | G.Adj v u} == #{u | G.Adj x u}) = false := by
      simp [hne.1, hne.2]
    simp only [hne', Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_map, List.mem_range] at h2
    rcases h2 with ⟨rIvs, ⟨⟨nbrs, kr⟩, ⟨r, hr, heq1⟩, rfl⟩, hall_ivs⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
    rw [List.all_eq_true] at hall_ivs
    have hkr : kList.getD r 0 = k ⟨r, hr⟩ := hkList ⟨r, hr⟩
    have hkp_le : #{l ∈ L | D.Adj (c ⟨r, hr⟩) l} ≤ k ⟨r, hr⟩ := by have := hkp_add_km ⟨r, hr⟩; omega
    have hkm_eq : k ⟨r, hr⟩ - #{l ∈ L | D.Adj (c ⟨r, hr⟩) l} = #{l ∈ L | D.Adj l (c ⟨r, hr⟩)} := by
      have := hkp_add_km ⟨r, hr⟩; omega
    have hiv_mem : (max (reqCap (splitBasesList (precompNbrs m edges kList r) mask).1)
        (listSum (splitBasesList (precompNbrs m edges kList r) mask).1 + #{l ∈ L | D.Adj (c ⟨r, hr⟩) l}),
        (2 * n - 3) - max (reqCap (splitBasesList (precompNbrs m edges kList r) mask).2)
        (listSum (splitBasesList (precompNbrs m edges kList r) mask).2 + #{l ∈ L | D.Adj l (c ⟨r, hr⟩)})) ∈
        ivsForR n (precompNbrs m edges kList r) mask (kList.getD r 0) := by
      simp only [ivsForR, List.mem_map, List.mem_range]
      refine ⟨#{l ∈ L | D.Adj (c ⟨r, hr⟩) l}, by omega, ?_⟩
      rw [hkr, hkm_eq]
    have hcov := hall_ivs _ hiv_mem
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with (hcy | hcx) | hcv
    · exact hnot_cov y ⟨r, hr⟩ hcy
    · exact hnot_cov x ⟨r, hr⟩ hcx
    · exact hnot_cov v ⟨r, hr⟩ hcv
  -- Refute the 3 bad pairs
  rcases hbad _ hxy_bad with ⟨hn10, hp⟩ | ⟨hn11, hp | hp⟩
  · subst hn10
    have hy6 : #{u | G.Adj y u} = 6 := (Prod.mk.inj hp).1
    have hx15 : #{u | G.Adj x u} = 15 := (Prod.mk.inj hp).2
    exact no_bimodal_6_15 (by omega) hG h2S (fun v => by simpa [hy6, hx15] using hbi v)
  · subst hn11
    have hy2 : #{u | G.Adj y u} = 2 := (Prod.mk.inj hp).1
    have hx13 : #{u | G.Adj x u} = 13 := (Prod.mk.inj hp).2
    exact no_bimodal_2_13 (by omega) hG (fun v => by simpa [hy2, hx13] using hbi v)
  · subst hn11
    have hy6 : #{u | G.Adj y u} = 6 := (Prod.mk.inj hp).1
    have hx17 : #{u | G.Adj x u} = 17 := (Prod.mk.inj hp).2
    exact no_bimodal_6_17 (by omega) hG (fun v => by simpa [hy6, hx17] using hbi v)

lemma checkTreeMasks_sound {n m : ℕ} {edges : List (ℕ × ℕ)} {leaves : List ℕ} {badPairs : List (ℕ × ℕ)}
    {maskStart maskCount : ℕ}
    (h : checkTreeMasks n m edges leaves badPairs maskStart maskCount = true) :
    ∀ mask, maskStart ≤ mask → mask < maskStart + maskCount → ∀ k ∈ genK m leaves,
      let pre := (List.range m).map fun r => (precompNbrs m edges k r, k.getD r 0)
      checkOnePre n badPairs pre mask = true := by
  intro mask hlo hhi k hk
  dsimp only [checkTreeMasks] at h
  rw [List.all_eq_true] at h
  have h1 := h k hk
  rw [List.all_eq_true] at h1
  exact h1 mask (by rw [List.mem_range'_1]; omega)

theorem t_star5 : checkTreeMasks 10 5 [(0,1),(0,2),(0,3),(0,4)] [1,2,3,4] [] 0 16 = true := by decide
theorem t_fork5 : checkTreeMasks 10 5 [(0,1),(1,2),(2,3),(2,4)] [0,3,4] [] 0 16 = true := by decide
theorem t_P5 : checkTreeMasks 10 5 [(0,1),(1,2),(2,3),(3,4)] [0,4] [(6,15)] 0 16 = true := by decide

theorem t_star6 : checkTreeMasks 11 6 [(0,1),(0,2),(0,3),(0,4),(0,5)] [1,2,3,4,5] [] 0 32 = true := by decide
theorem t_star6_ext : checkTreeMasks 11 6 [(0,1),(0,2),(0,3),(0,4),(4,5)] [1,2,3,5] [] 0 32 = true := by decide
theorem t_double_fork6 : checkTreeMasks 11 6 [(0,1),(0,2),(0,3),(3,4),(3,5)] [1,2,4,5] [] 0 32 = true := by decide
theorem t_fork6_end : checkTreeMasks 11 6 [(0,1),(1,2),(2,3),(3,4),(3,5)] [0,4,5] [] 0 32 = true := by decide
theorem t_fork6_mid : checkTreeMasks 11 6 [(0,1),(1,2),(2,3),(3,4),(2,5)] [0,4,5] [(2,13),(6,17)] 0 32 = true := by decide
theorem t_P6_lo : checkTreeMasks 11 6 [(0,1),(1,2),(2,3),(3,4),(4,5)] [0,5] [] 0 16 = true := by decide
theorem t_P6_hi : checkTreeMasks 11 6 [(0,1),(1,2),(2,3),(3,4),(4,5)] [0,5] [] 16 16 = true := by decide

end OMA.SumnerR4H2R1H2R1H1R1H2R1H1

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.SumnerR4H2R1H2R1H1R1H2R1H1

theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn ih W _ _ D _ hW hD L hL _ hk3 _ hL5 V _ _ G _ hV hG h2S _ _ hhi
  classical
  have hn1011 : n = 10 ∨ n = 11 := by omega
  obtain ⟨T, hT, hO⟩ := hD
  have hD' : IsOrientedTree D := ⟨T, hT, hO⟩
  let C : Finset W := Finset.univ \ L
  have hC_card : C.card = n - 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, hW, hL5]
  obtain ⟨_, _, hTC⟩ := core_isTree hT hO (by omega) L hL
  rcases hn1011 with rfl | rfl
  · let e0 : Fin 5 ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC_card)).symm
    let T5 : SimpleGraph (Fin 5) := SimpleGraph.comap (fun i => (e0 i).1) T
    let iso5 : T5 ≃g T.induce (C : Set W) := { toEquiv := e0, map_rel_iff' := fun {_ _} => Iff.rfl }
    have hT5 : T5.IsTree := by
      refine ⟨?_, ?_⟩
      · have : Nonempty (Fin 5) := ⟨0⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨p⟩ := hTC.connected.preconnected (e0 a) (e0 b)
        exact ⟨(p.map iso5.symm.toHom).copy
          (show iso5.symm.toHom (e0 a) = a from e0.symm_apply_apply a)
          (show iso5.symm.toHom (e0 b) = b from e0.symm_apply_apply b)⟩
      · intro a w hw
        exact hTC.isAcyclic _ (hw.map (f := iso5.toHom) (show Function.Injective iso5.toHom from fun _ _ h => e0.injective h))
    rcases classify_tree_5 hT5 with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact solve_of_core_tree (Or.inl rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(0,2),(0,3),(0,4)] rfl (by decide) (by decide) he [1,2,3,4] (by decide) [] (by simp)
        (fun mask hmask => checkTreeMasks_sound t_star5 mask (Nat.zero_le _) hmask)
    · exact solve_of_core_tree (Or.inl rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(1,2),(2,3),(2,4)] rfl (by decide) (by decide) he [0,3,4] (by decide) [] (by simp)
        (fun mask hmask => checkTreeMasks_sound t_fork5 mask (Nat.zero_le _) hmask)
    · exact solve_of_core_tree (Or.inl rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(1,2),(2,3),(3,4)] rfl (by decide) (by decide) he [0,4] (by decide) [(6,15)]
        (by intro p hp; simp at hp; left; exact ⟨rfl, hp⟩)
        (fun mask hmask => checkTreeMasks_sound t_P5 mask (Nat.zero_le _) hmask)
  · let e0 : Fin 6 ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hC_card)).symm
    let T6 : SimpleGraph (Fin 6) := SimpleGraph.comap (fun i => (e0 i).1) T
    let iso6 : T6 ≃g T.induce (C : Set W) := { toEquiv := e0, map_rel_iff' := fun {_ _} => Iff.rfl }
    have hT6 : T6.IsTree := by
      refine ⟨?_, ?_⟩
      · have : Nonempty (Fin 6) := ⟨0⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨p⟩ := hTC.connected.preconnected (e0 a) (e0 b)
        exact ⟨(p.map iso6.symm.toHom).copy
          (show iso6.symm.toHom (e0 a) = a from e0.symm_apply_apply a)
          (show iso6.symm.toHom (e0 b) = b from e0.symm_apply_apply b)⟩
      · intro a w hw
        exact hTC.isAcyclic _ (hw.map (f := iso6.toHom) (show Function.Injective iso6.toHom from fun _ _ h => e0.injective h))
    rcases classify_tree_6 hT6 with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact solve_of_core_tree (Or.inr rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(0,2),(0,3),(0,4),(0,5)] rfl (by decide) (by decide) he [1,2,3,4,5] (by decide) [] (by simp)
        (fun mask hmask => checkTreeMasks_sound t_star6 mask (Nat.zero_le _) hmask)
    · exact solve_of_core_tree (Or.inr rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(0,2),(0,3),(0,4),(4,5)] rfl (by decide) (by decide) he [1,2,3,5] (by decide) [] (by simp)
        (fun mask hmask => checkTreeMasks_sound t_star6_ext mask (Nat.zero_le _) hmask)
    · exact solve_of_core_tree (Or.inr rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(0,2),(0,3),(3,4),(3,5)] rfl (by decide) (by decide) he [1,2,4,5] (by decide) [] (by simp)
        (fun mask hmask => checkTreeMasks_sound t_double_fork6 mask (Nat.zero_le _) hmask)
    · exact solve_of_core_tree (Or.inr rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(1,2),(2,3),(3,4),(3,5)] rfl (by decide) (by decide) he [0,4,5] (by decide) [] (by simp)
        (fun mask hmask => checkTreeMasks_sound t_fork6_end mask (Nat.zero_le _) hmask)
    · exact solve_of_core_tree (Or.inr rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(1,2),(2,3),(3,4),(2,5)] rfl (by decide) (by decide) he [0,4,5] (by decide) [(2,13),(6,17)]
        (by intro p hp; simp at hp; right; exact ⟨rfl, hp⟩)
        (fun mask hmask => checkTreeMasks_sound t_fork6_mid mask (Nat.zero_le _) hmask)
    · exact solve_of_core_tree (Or.inr rfl) rfl ih hW hD' hT hO L hL hL5 hV hG h2S hhi (e.trans e0)
        [(0,1),(1,2),(2,3),(3,4),(4,5)] rfl (by decide) (by decide) he [0,5] (by decide) [] (by simp)
        (fun mask hmask => by
          by_cases h16 : mask < 16
          · exact checkTreeMasks_sound t_P6_lo mask (Nat.zero_le _) h16
          · exact checkTreeMasks_sound t_P6_hi mask (by omega) (by omega))


