import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Sumner's Universal Tournament Conjecture for Near-Regular Tournaments (`δ ≥ n - 5`) and Singleton-Parent Trees (`|L| ≥ 10`)

Proves `OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1`:
every oriented tree `D` on `n ≥ 2` vertices with `|L| ≥ 10` leaves, `n - |L| ≥ 2` core vertices,
and at most one leaf per core vertex embeds into every tournament `G` on `2n - 2` vertices with
minimum out- and in-degree at least `n - 5`.
-/

namespace SumnerAlphaFourSingleton

open SimpleGraph Digraph SumnerUniversalTournamentConjecture

open Finset

private lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

private lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

private lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

private lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

private lemma degree_sum_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) (v : V) (hv : v ∈ P) :
    (P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card = P.card - 1 := by
  have hdisj : Disjoint (P.filter (G.Adj v)) (P.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hw =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hunion : P.filter (G.Adj v) ∪ P.filter (fun u => G.Adj u v) = P.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨huP, h⟩ | ⟨huP, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, huP⟩
      · exact ⟨ne_of_adj_tourn hG h, huP⟩
    · rintro ⟨hne, huP⟩
      rcases adj_or_rev_tourn hG hne.symm with h | h
      · exact Or.inl ⟨huP, h⟩
      · exact Or.inr ⟨huP, h⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv] at hc
  exact hc

private lemma sum_outDeg_eq_sum_inDeg {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    ∑ v ∈ P, (P.filter (G.Adj v)).card = ∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma two_mul_sum_inDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card) = P.card * (P.card - 1) := by
  have hsum : ∑ v ∈ P, ((P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card) =
      ∑ _v ∈ P, (P.card - 1) :=
    Finset.sum_congr rfl fun v hv => degree_sum_finset hG P v hv
  rw [Finset.sum_add_distrib, sum_outDeg_eq_sum_inDeg G P, Finset.sum_const, smul_eq_mul] at hsum
  omega

private lemma two_mul_sum_outDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (G.Adj v)).card) = P.card * (P.card - 1) := by
  rw [sum_outDeg_eq_sum_inDeg G P]
  exact two_mul_sum_inDeg_finset hG P

private lemma exists_outDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra! hlt
  have hle : ∀ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤ 2 * n - 4 :=
    fun v _ => by have := hlt v; omega
  have hsum_le : ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤
      (Finset.univ : Finset V).card * (2 * n - 4) := by
    calc ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card
        ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 * n - 4) := Finset.sum_le_sum hle
      _ = (Finset.univ : Finset V).card * (2 * n - 4) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum] at hsum_le
  have h2 := two_mul_sum_outDeg_finset hG (Finset.univ : Finset V)
  rw [Finset.card_univ, hV] at hsum_le h2
  have hlt_mul : (2 * n - 2) * (2 * n - 4) < (2 * n - 2) * (2 * n - 2 - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma exists_inDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
  let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
  have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
  exact exists_outDeg_ge_n_sub_one hn Grev hV hGrev

private lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w; by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

private theorem degree_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

private theorem unique_neighbor {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

private theorem path_stays_in_core {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) →
      ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h; apply hno; subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1; omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

private theorem core_isTree {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W)) :
    (T.induce ({w : W | T.degree w ≠ 1} : Set W)).IsTree := by
  have hpre : (T.induce ({w : W | T.degree w ≠ 1} : Set W)).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩

private theorem path_of_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b z : W} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : T.Adj a b) (p : T.Walk a z) (hp : p.IsPath) : z = a ∨ z = b := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ w _ haw q =>
    have e : w = b := unique_neighbor T ha haw hab
    subst w
    cases q with
    | nil => exact Or.inr rfl
    | @cons _ t _ hbt q' =>
      have e' : t = a := unique_neighbor T hb hbt hab.symm
      subst t
      have hno := (Walk.cons_isPath_iff _ _).mp hp |>.2
      exact (hno (List.mem_cons_of_mem _ q'.start_mem_support)).elim

private theorem no_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    {a b : ({w : W | T.degree w = 1} : Set W)} (hab : T.Adj a.val b.val) : False := by
  obtain ⟨c⟩ := hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val c.val
  rcases path_of_adjacent_leaves T a.property b.property hab p hp with h | h
  · exact c.property (h.symm ▸ a.property)
  · exact c.property (h.symm ▸ b.property)

private theorem leaf_parent_exists {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    (a : ({w : W | T.degree w = 1} : Set W)) :
    ∃ p : ({w : W | T.degree w ≠ 1} : Set W), T.Adj a.val p.val := by
  have ha : 0 < T.degree a.val := by rw [a.property]; decide
  obtain ⟨p, hap⟩ := (T.degree_pos_iff_exists_adj a.val).mp ha
  have hp : p ∈ ({w : W | T.degree w ≠ 1} : Set W) :=
    fun e => no_adjacent_leaves T hT hc (a := a) (b := ⟨p, e⟩) hap
  exact ⟨⟨p, hp⟩, hap⟩

set_option maxHeartbeats 1600000 in
/-- **Master Core-Edge + Hall-Deficit Theorem**:
Given an oriented tree `D` on `n` vertices with leaf set `L` (`|L| = k`), core `C = W \ L`
(`|C| = n - k ≥ 2`), and a tournament `G` on `2n - 2` vertices with minimum semidegree
`δ⁰(G) ≥ n - 1 - a` (`1 ≤ a ≤ k`), suppose there is a core vertex `r0 ∈ C` and `signOut : Bool`
such that NO nonempty Hall-obstruction leaf set `S ⊆ L` can arise at the tree level:
specifically, for every `d` with `d < a` and `1 ≤ k - d`, there do NOT exist disjoint subsets
`Aplus, Aminus ⊆ C` with:
  1. `(signOut = true → r0 ∉ Aplus)` and `(signOut = false → r0 ∉ Aminus)`
  2. `k - d ≤ ∑ p ∈ Aplus, k+(p) + ∑ q ∈ Aminus, k-(q)`
  3. `∀ p ∈ Aplus, deg^-_{C}(p) ≤ a - d - 1` and
     `Aplus.card * (Aplus.card - 1) + 2 * #{(q, p) ∈ (C \ Aplus) × Aplus | D.Adj q p} ≤ 2 * Aplus.card * (a - d - 1)`
  4. `∀ q ∈ Aminus, deg^+_{C}(q) ≤ a - d - 1` and
     `Aminus.card * (Aminus.card - 1) + 2 * #{(q, p) ∈ Aminus × (C \ Aminus) | D.Adj q p} ≤ 2 * Aminus.card * (a - d - 1)`.
Then `Embeds D G` holds! -/
lemma embeds_of_master_hall_criterion {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hak : a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (r0 : W)
    (hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1)
    (signOut : Bool)
    (hNoObs :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ d : ℕ, d < a → 1 ≤ Lset.card - d →
        ∀ Aplus Aminus : Finset W,
          Aplus ⊆ Cset → Aminus ⊆ Cset → Disjoint Aplus Aminus →
          (signOut = true → r0 ∉ Aplus) →
          (signOut = false → r0 ∉ Aminus) →
          (∀ p ∈ Aplus, (Cset.filter (fun q => D.Adj q p)).card ≤ a - d - 1) →
          (∀ q ∈ Aminus, (Cset.filter (fun p => D.Adj q p)).card ≤ a - d - 1) →
          Aplus.card * (Aplus.card - 1) +
            2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
            2 * Aplus.card * (a - d - 1) →
          Aminus.card * (Aminus.card - 1) +
            2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
            2 * Aminus.card * (a - d - 1) →
          (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
            (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let k := Lset.card
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := by
    intro w; simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := by
    intro w; simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hcore2' : 2 ≤ n - k := hcore2
  have hm_ge2 : 2 ≤ m := by omega
  have hk_ge_a : a ≤ k := hak
  have hr0_deg : T.degree r0 ≠ 1 := by rw [hdeg_eq]; exact hr0_core
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨r0, hr0_deg⟩⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph ({w : W | T.degree w ≠ 1} : Set W) := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), hTc,
     fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card ({w : W | T.degree w ≠ 1} : Set W) = m :=
    Fintype.card_of_subtype Cset (fun w => hC_iff w)
  -- Choose anchor vertex v0 in V with degree >= n - 1 in direction signOut
  have hex_v0 : ∃ v0 : V,
      (signOut = true → n - 1 ≤ (Finset.univ.filter (G.Adj v0)).card) ∧
      (signOut = false → n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v0)).card) := by
    by_cases hso : signOut = true
    · obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun _ => hv0, fun hf => by rw [hso] at hf; cases hf⟩
    · obtain ⟨v0, hv0⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun ht => absurd ht hso, fun _ => hv0⟩
  obtain ⟨v0, hv0_out, hv0_in⟩ := hex_v0
  let r0_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨r0, hr0_deg⟩
  obtain ⟨f, hf_inj, hf_r0⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc hcard_core hDc
    r0_sub G hG.1 (n - 1 - a) (by omega) hSemi v0
  let fc : ({w : W | T.degree w ≠ 1} : Set W) → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  -- Leaf type and candidate choices in F
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  -- Helper: split neighbors of any fc p into F and used.erase (fc p)
  have hsplit_out : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  -- Verify Hall's Marriage Condition on Lsub!
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = k - S.card := ⟨_, rfl⟩
    have hSkd : S.card = k - d := by omega
    have h1_le_kd : 1 ≤ k - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ k - d - 1 := by rw [hUS_eq]; omega
    -- 1. Every leaf l ∈ S has choices(l).card ≥ k - a, so d < a!
    obtain ⟨l0, hl0S⟩ := hSne
    have hchoices_lb : ∀ l : Lsub, k - a ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt_a : d < a := by
      have := hchoices_lb l0
      omega
    -- 2. Define Aplus and Aminus in Cset
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Csub := ({w : W | T.degree w ≠ 1} : Set W)
    let Aplus_sub : Finset Csub := Splus.image parent
    let Aminus_sub : Finset Csub := Sminus.image parent
    let embC : Csub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    let Aplus : Finset W := Aplus_sub.map embC
    let Aminus : Finset W := Aminus_sub.map embC
    have hAp_sub : Aplus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    have hAm_sub : Aminus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    -- 3. Disjoint Aplus Aminus: if p ∈ both, choices(l+) ∪ choices(l-) = F, size n+k-2 ≥ k ≥ S.card!
    have hDisj_sub : Disjoint Aplus_sub Aminus_sub := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨lp, hlpS, hlp_eq⟩ := Finset.mem_image.mp hp1
      obtain ⟨lm, hlmS, hlm_eq⟩ := Finset.mem_image.mp hp2
      have hlp_in : lp ∈ S := (Finset.mem_filter.mp hlpS).1
      have hlp_out : isOut lp := (Finset.mem_filter.mp hlpS).2
      have hlm_in : lm ∈ S := (Finset.mem_filter.mp hlmS).1
      have hlm_nout : ¬ isOut lm := (Finset.mem_filter.mp hlmS).2
      have hF_sub : F ⊆ U_S := by
        rw [hUS_eq]
        intro z hzF
        have hzne : z ≠ fc p := fun heq =>
          (Finset.mem_sdiff.mp hzF).2 (heq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ p))
        rcases adj_or_rev_tourn hG hzne.symm with h1 | h2
        · apply Finset.subset_biUnion_of_mem choices hlp_in
          simp only [choices, hlp_out, ↓reduceIte, hlp_eq, Finset.mem_filter]
          exact ⟨hzF, h1⟩
        · apply Finset.subset_biUnion_of_mem choices hlm_in
          simp only [choices, hlm_nout, ↓reduceIte, hlm_eq, Finset.mem_filter]
          exact ⟨hzF, h2⟩
      have hF_le := Finset.card_le_card hF_sub
      omega
    have hDisj : Disjoint Aplus Aminus := Finset.disjoint_map embC |>.mpr hDisj_sub
    -- 4. Pinned r0 exclusion
    have hr0_not_Ap : signOut = true → r0 ∉ Aplus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_out hso
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lp).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par, hfc_r0]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    have hr0_not_Am : signOut = false → r0 ∉ Aminus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hp
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_in hso
      have h1 := hsplit_in r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u v0)).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par, hfc_r0]
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      omega
    -- 5. Key bound: for every p ∈ Aplus_sub, |N^-_G(fc p) ∩ used| ≤ a - d - 1,
    --    and for every q ∈ Aminus_sub, |N^+_G(fc q) ∩ used| ≤ a - d - 1!
    have hin_used_le : ∀ p ∈ Aplus_sub,
        (used.filter (fun u => G.Adj u (fc p))).card ≤ a - d - 1 := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      omega
    have hout_used_le : ∀ q ∈ Aminus_sub,
        (used.filter (G.Adj (fc q))).card ≤ a - d - 1 := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      omega
    -- 6. Helper injection map from Cset to V
    let fcW : W → V := fun q => if hq : T.degree q ≠ 1 then fc ⟨q, hq⟩ else v0
    have hfcW_eq : ∀ (q : W) (hq : T.degree q ≠ 1), fcW q = fc ⟨q, hq⟩ :=
      fun q hq => dif_pos hq
    have hfcW_inj : ∀ q1 ∈ Cset, ∀ q2 ∈ Cset, fcW q1 = fcW q2 → q1 = q2 := by
      intro q1 hq1 q2 hq2 heq
      have h1 : T.degree q1 ≠ 1 := (hC_iff q1).mp hq1
      have h2 : T.degree q2 ≠ 1 := (hC_iff q2).mp hq2
      rw [hfcW_eq q1 h1, hfcW_eq q2 h2] at heq
      exact congrArg Subtype.val (hfc_inj heq)
    -- Individual core degree bounds
    have hCoreIn_le : ∀ w ∈ Aplus, (Cset.filter (fun q => D.Adj q w)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
      have hle := hin_used_le p hp
      have hinj_map : (Cset.filter (fun q => D.Adj q p.val)).card ≤
          (used.filter (fun u => G.Adj u (fc p))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro q hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
          have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1
          let q_sub : Csub := ⟨q, hqC⟩
          rw [hfcW_eq q hqC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub),
            f.map_adj' (u := q_sub) (v := p) hq.2⟩
        · intro q1 hq1 q2 hq2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          exact hfcW_inj q1 hq1.1 q2 hq2.1 heq
      exact hinj_map.trans hle
    have hCoreOut_le : ∀ w ∈ Aminus, (Cset.filter (fun p => D.Adj w p)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw
      have hle := hout_used_le q hq
      have hinj_map : (Cset.filter (fun p => D.Adj q.val p)).card ≤
          (used.filter (G.Adj (fc q))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
          have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1
          let p_sub : Csub := ⟨p, hpC⟩
          rw [hfcW_eq p hpC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub),
            f.map_adj' (u := q) (v := p_sub) hp.2⟩
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          exact hfcW_inj p1 hp1.1 p2 hp2.1 heq
      exact hinj_map.trans hle
    -- 7. Master Tournament + Core-Edge Sum Inequality for Aplus
    have hMaster_Ap :
        Aplus.card * (Aplus.card - 1) +
          2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
          2 * Aplus.card * (a - d - 1) := by
      let Pplus : Finset V := Aplus_sub.image fc
      have hPp_card : Pplus.card = Aplus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hpt : ∀ p ∈ Aplus_sub,
          (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            (used.filter (fun u => G.Adj u (fc p))).card := by
        intro p hp
        have hPp_sub_used : Pplus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aplus_sub)
        have hdisj : Disjoint (Pplus.filter (fun u => G.Adj u (fc p)))
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pplus.filter (fun u => G.Adj u (fc p)) ∪
            (used \ Pplus).filter (fun u => G.Adj u (fc p)) =
            used.filter (fun u => G.Adj u (fc p)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPp_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pplus <;> tauto
        have hcard_eq : (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card =
            (used.filter (fun u => G.Adj u (fc p))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1.1
            let q_sub : Csub := ⟨q, hqC⟩
            rw [hfcW_eq q hqC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub), ?_⟩,
              f.map_adj' (u := q_sub) (v := p) hq.2⟩
            intro hmemP
            obtain ⟨q', hq'Ap, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hqq' : q_sub = q' := hfc_inj hfc_eq.symm
            apply hq.1.2
            exact Finset.mem_map.mpr ⟨q', hq'Ap, (congrArg Subtype.val hqq').symm⟩
          · intro q1 hq1 q2 hq2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq1 hq2
            exact hfcW_inj q1 hq1.1.1 q2 hq2.1.1 heq
        omega
      have hsum1 : ∑ p ∈ Aplus_sub,
          ((Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card) ≤
          ∑ p ∈ Aplus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun p hp => (hpt p hp).trans (hin_used_le p hp)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ p ∈ Aplus_sub, (Pplus.filter (fun u => G.Adj u (fc p))).card =
          ∑ v ∈ Pplus, (Pplus.filter (fun u => G.Adj u v)).card :=
        (Finset.sum_image (f := fun v => (Pplus.filter (fun u => G.Adj u v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ p ∈ Aplus_sub, ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card =
          ∑ w ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q w)).card :=
        (Finset.sum_map Aplus_sub embC
          (fun w => ((Cset \ Aplus).filter (fun q => D.Adj q w)).card)).symm
      have h2P := two_mul_sum_inDeg_finset hG Pplus
      have hAp_cnt : Aplus_sub.card = Aplus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAp_cnt] at hsum1
      rw [hPp_card] at h2P
      have hmul_assoc1 : 2 * (Aplus.card * (a - d - 1)) = 2 * Aplus.card * (a - d - 1) := by ring
      omega
    -- 8. Master Tournament + Core-Edge Sum Inequality for Aminus
    have hMaster_Am :
        Aminus.card * (Aminus.card - 1) +
          2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
          2 * Aminus.card * (a - d - 1) := by
      let Pminus : Finset V := Aminus_sub.image fc
      have hPm_card : Pminus.card = Aminus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hqt : ∀ q ∈ Aminus_sub,
          (Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            (used.filter (G.Adj (fc q))).card := by
        intro q hq
        have hPm_sub_used : Pminus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aminus_sub)
        have hdisj : Disjoint (Pminus.filter (G.Adj (fc q)))
            ((used \ Pminus).filter (G.Adj (fc q))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pminus.filter (G.Adj (fc q)) ∪
            (used \ Pminus).filter (G.Adj (fc q)) =
            used.filter (G.Adj (fc q)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPm_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pminus <;> tauto
        have hcard_eq : (Pminus.filter (G.Adj (fc q))).card +
            ((used \ Pminus).filter (G.Adj (fc q))).card =
            (used.filter (G.Adj (fc q))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            ((used \ Pminus).filter (G.Adj (fc q))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1.1
            let p_sub : Csub := ⟨p, hpC⟩
            rw [hfcW_eq p hpC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub), ?_⟩,
              f.map_adj' (u := q) (v := p_sub) hp.2⟩
            intro hmemP
            obtain ⟨p', hp'Am, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hpp' : p_sub = p' := hfc_inj hfc_eq.symm
            apply hp.1.2
            exact Finset.mem_map.mpr ⟨p', hp'Am, (congrArg Subtype.val hpp').symm⟩
          · intro p1 hp1 p2 hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp1 hp2
            exact hfcW_inj p1 hp1.1.1 p2 hp2.1.1 heq
        omega
      have hsum1 : ∑ q ∈ Aminus_sub,
          ((Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card) ≤
          ∑ q ∈ Aminus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun q hq => (hqt q hq).trans (hout_used_le q hq)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ q ∈ Aminus_sub, (Pminus.filter (G.Adj (fc q))).card =
          ∑ v ∈ Pminus, (Pminus.filter (G.Adj v)).card :=
        (Finset.sum_image (f := fun v => (Pminus.filter (G.Adj v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ q ∈ Aminus_sub, ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card =
          ∑ w ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj w p)).card :=
        (Finset.sum_map Aminus_sub embC
          (fun w => ((Cset \ Aminus).filter (fun p => D.Adj w p)).card)).symm
      have h2P := two_mul_sum_outDeg_finset hG Pminus
      have hAm_cnt : Aminus_sub.card = Aminus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAm_cnt] at hsum1
      rw [hPm_card] at h2P
      have hmul_assoc2 : 2 * (Aminus.card * (a - d - 1)) = 2 * Aminus.card * (a - d - 1) := by ring
      omega
    -- 9. Bound Splus.card and Sminus.card by leaf counts of Aplus and Aminus!
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    -- 10. Contradict hNoObs!
    have hlt_obs := hNoObs d hd_lt_a h1_le_kd Aplus Aminus hAp_sub hAm_sub hDisj
      hr0_not_Ap hr0_not_Am hCoreIn_le hCoreOut_le hMaster_Ap hMaster_Am
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < k - d at hlt_obs
    omega
  -- Apply Hall's Marriage Theorem!
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  -- Glue core embedding fc and leaf matching gL!
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)


-- ============================================================================
-- SECTION 2: Unconditional Theorems on the `[n - 4, n + 1]` Band (`α = 3`)
-- ============================================================================

lemma leaf_partition_sum {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    let Lset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    let Cset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
    Lset.card = ∑ p ∈ Cset, ((Lset.filter (fun l => D.Adj p l)).card +
                             (Lset.filter (fun l => D.Adj l p)).card) := by
  classical
  dsimp only
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : Cset.card + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hC_pos : 0 < Cset.card := by change 2 ≤ n - Lset.card at hcore2; omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hC_pos
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨c0, (hC_iff c0).mp hc0⟩⟩
  have hbiU : Lset = Cset.biUnion (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hlL
      have hldeg : T.degree l = 1 := (hL_iff l).mp hlL
      obtain ⟨p, hp⟩ := leaf_parent_exists T hT hc_ne ⟨l, hldeg⟩
      refine ⟨p.val, (hC_iff p.val).mpr p.property, hlL, ?_⟩
      rcases adj_or_rev_orient hO hp with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    · rintro ⟨_, _, hlL, _⟩; exact hlL
  have hpw : (Cset : Set W).PairwiseDisjoint
      (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_filter] at hl1 hl2
    have hldeg : T.degree l = 1 := (hL_iff l).mp hl1.1
    have hT1 : T.Adj l p1 := hl1.2.elim (fun h => (hO.1 p1 l h).symm) (hO.1 l p1)
    have hT2 : T.Adj l p2 := hl2.2.elim (fun h => (hO.1 p2 l h).symm) (hO.1 l p2)
    exact hne (unique_neighbor T hldeg hT1 hT2)
  have hcard_biU := congrArg Finset.card hbiU
  rw [Finset.card_biUnion hpw] at hcard_biU
  rw [hcard_biU]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdisj_dir : Disjoint (Lset.filter (fun l => D.Adj p l))
      (Lset.filter (fun l => D.Adj l p)) :=
    Finset.disjoint_left.mpr fun l h1 h2 => by
      have hpl := (Finset.mem_filter.mp h1).2
      have hlp := (Finset.mem_filter.mp h2).2
      exact ((hO.2 p l (hO.1 p l hpl)).mp hpl) hlp
  have hun_dir : Lset.filter (fun l => D.Adj p l ∨ D.Adj l p) =
      Lset.filter (fun l => D.Adj p l) ∪ Lset.filter (fun l => D.Adj l p) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hun_dir, Finset.card_union_of_disjoint hdisj_dir]

lemma disjoint_omission_out {α : Type*} [DecidableEq α]
    (C Aplus Aminus : Finset α) (kp km : α → ℕ)
    (hAp : Aplus ⊆ C) (hAm : Aminus ⊆ C) (hDisj : Disjoint Aplus Aminus)
    {r0 : α} (hr0C : r0 ∈ C) (hr0_not : r0 ∉ Aplus) :
    (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) + kp r0 +
      (∑ p ∈ C.erase r0, min (kp p) (km p)) ≤ ∑ p ∈ C, (kp p + km p) := by
  have hAp_sum : ∑ p ∈ Aplus, kp p = ∑ p ∈ C, (if p ∈ Aplus then kp p else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAp]
  have hAm_sum : ∑ q ∈ Aminus, km q = ∑ p ∈ C, (if p ∈ Aminus then km p else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAm]
  rw [hAp_sum, hAm_sum, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ hr0C]
  rw [← Finset.add_sum_erase C (fun p => kp p + km p) hr0C]
  have hr0_term : (if r0 ∈ Aplus then kp r0 else 0) + (if r0 ∈ Aminus then km r0 else 0) + kp r0 ≤
      kp r0 + km r0 := by
    simp only [hr0_not, ↓reduceIte, zero_add]
    split_ifs <;> omega
  have her_le : ∑ p ∈ C.erase r0,
      ((if p ∈ Aplus then kp p else 0) + (if p ∈ Aminus then km p else 0) + min (kp p) (km p)) ≤
      ∑ p ∈ C.erase r0, (kp p + km p) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hnotboth : ¬ (p ∈ Aplus ∧ p ∈ Aminus) :=
      fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hDisj h1 h2
    by_cases h1 : p ∈ Aplus <;> by_cases h2 : p ∈ Aminus
    · exact absurd ⟨h1, h2⟩ hnotboth
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
  rw [Finset.sum_add_distrib] at her_le
  omega

lemma disjoint_omission_in {α : Type*} [DecidableEq α]
    (C Aplus Aminus : Finset α) (kp km : α → ℕ)
    (hAp : Aplus ⊆ C) (hAm : Aminus ⊆ C) (hDisj : Disjoint Aplus Aminus)
    {r0 : α} (hr0C : r0 ∈ C) (hr0_not : r0 ∉ Aminus) :
    (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) + km r0 +
      (∑ p ∈ C.erase r0, min (kp p) (km p)) ≤ ∑ p ∈ C, (kp p + km p) := by
  have h := disjoint_omission_out C Aminus Aplus km kp hAm hAp hDisj.symm hr0C hr0_not
  have hmin_comm : ∑ p ∈ C.erase r0, min (km p) (kp p) = ∑ p ∈ C.erase r0, min (kp p) (km p) :=
    Finset.sum_congr rfl fun p _ => Nat.min_comm _ _
  have hadd_comm : ∑ p ∈ C, (km p + kp p) = ∑ p ∈ C, (kp p + km p) :=
    Finset.sum_congr rfl fun p _ => Nat.add_comm _ _
  rw [hmin_comm, hadd_comm] at h
  omega


private lemma card_le_one_of_all_eq {α : Type*} [DecidableEq α] (s : Finset α)
    (h : ∀ a ∈ s, ∀ b ∈ s, a = b) : s.card ≤ 1 := by
  by_contra hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have her : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp her
  exact Finset.ne_of_mem_erase hb (h b (Finset.mem_of_mem_erase hb) a ha)

private lemma eq_of_subset_of_card_ge {α : Type*} [DecidableEq α] {s t : Finset α}
    (hsub : s ⊆ t) (hcard : t.card ≤ s.card) : s = t := by
  ext x
  refine ⟨fun hx => hsub hx, fun hx => ?_⟩
  by_contra hxns
  have hpos : 0 < (t \ s).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxns⟩⟩
  rw [Finset.card_sdiff_of_subset hsub] at hpos
  omega

private lemma exists_ne_of_two_le_card {α : Type*} [DecidableEq α] {s : Finset α}
    (h : 2 ≤ s.card) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have her : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp her
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm⟩

private lemma leaf_ext_candidates_ge_two {m' d : ℕ} (hm' : 1 ≤ m') (hmd : m' + 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hirr : ∀ v : V, ¬ G.Adj v v)
    (hdeg : ∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                     d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card)
    (img : Finset V) (himg : img.card = m') (vp : V) (hvp : vp ∈ img) (isOut : Bool) :
    ∃ cand : Finset V, 2 ≤ cand.card ∧
      ∀ z ∈ cand, z ∉ img ∧
        (isOut = true → G.Adj vp z) ∧ (isOut = false → G.Adj z vp) := by
  by_cases ho : isOut = true
  · refine ⟨(Finset.univ.filter (fun u : V => G.Adj vp u)) \ img, ?_, ?_⟩
    · have hsub : (Finset.univ.filter (fun u : V => G.Adj vp u)) \ (img.erase vp) ⊆
          (Finset.univ.filter (fun u : V => G.Adj vp u)) \ img := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase] at hu ⊢
        refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
        intro heq; exact hirr u (heq ▸ hu.1)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.le_card_sdiff (img.erase vp)
        (Finset.univ.filter (fun u : V => G.Adj vp u))
      have hc3 : (img.erase vp).card = m' - 1 := by
        rw [Finset.card_erase_of_mem hvp, himg]
      have hd_le := (hdeg vp).1
      omega
    · intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨hz.2, fun _ => hz.1, fun hf => by rw [ho] at hf; cases hf⟩
  · refine ⟨(Finset.univ.filter (fun u : V => G.Adj u vp)) \ img, ?_, ?_⟩
    · have hsub : (Finset.univ.filter (fun u : V => G.Adj u vp)) \ (img.erase vp) ⊆
          (Finset.univ.filter (fun u : V => G.Adj u vp)) \ img := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase] at hu ⊢
        refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
        intro heq; exact hirr u (heq ▸ hu.1)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.le_card_sdiff (img.erase vp)
        (Finset.univ.filter (fun u : V => G.Adj u vp))
      have hc3 : (img.erase vp).card = m' - 1 := by
        rw [Finset.card_erase_of_mem hvp, himg]
      have hd_le := (hdeg vp).2
      omega
    · intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨hz.2, fun ht => absurd ht ho, fun _ => hz.1⟩

private lemma leaf_ext_digraph_cand_ge_two {W : Type} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {l p : W} (hTlp : T.Adj l p)
    {m' d : ℕ} (hm' : 1 ≤ m') (hmd : m' + 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hirr : ∀ v : V, ¬ G.Adj v v)
    (hdeg : ∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                     d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card)
    (img : Finset V) (himg : img.card = m') (vp : V) (hvp : vp ∈ img) :
    ∃ cand : Finset V, 2 ≤ cand.card ∧
      ∀ z ∈ cand, z ∉ img ∧
        (D.Adj p l → G.Adj vp z) ∧ (D.Adj l p → G.Adj z vp) := by
  rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
  · obtain ⟨cand, hc2, hcmem⟩ :=
      leaf_ext_candidates_ge_two hm' hmd G hirr hdeg img himg vp hvp true
    refine ⟨cand, hc2, fun z hz => ?_⟩
    obtain ⟨hni, hout, _⟩ := hcmem z hz
    exact ⟨hni, fun _ => hout rfl, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
  · obtain ⟨cand, hc2, hcmem⟩ :=
      leaf_ext_candidates_ge_two hm' hmd G hirr hdeg img himg vp hvp false
    refine ⟨cand, hc2, fun z hz => ?_⟩
    obtain ⟨hni, _, hin⟩ := hcmem z hz
    exact ⟨hni, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hin rfl⟩

private lemma pick_from_cand_avoid_one {V : Type} [DecidableEq V]
    {cand bad : Finset V} (hc : 2 ≤ cand.card) (hb : bad.card ≤ 1) :
    ∃ z ∈ cand, z ∉ bad := by
  have hpos : 0 < (cand \ bad).card := by
    have := Finset.le_card_sdiff bad cand
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  exact ⟨z, (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩



lemma card_le_seven_sub_two_mul {m e d : ℕ} (hd : d < 4)
    (h : m * (m - 1) + 2 * e ≤ 2 * m * (4 - d - 1)) : m ≤ 7 - 2 * d := by
  by_contra hgt
  push Not at hgt
  have h1 : m * (m - 1) ≤ 2 * m * (4 - d - 1) := le_trans (Nat.le_add_right _ _) h
  have hm_pos : 0 < m := by omega
  have h2 : m - 1 ≤ 2 * (4 - d - 1) := by
    have : m * (m - 1) ≤ m * (2 * (4 - d - 1)) := by
      calc m * (m - 1) ≤ 2 * m * (4 - d - 1) := h1
        _ = m * (2 * (4 - d - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left this hm_pos
  omega

/-- A 5-tuple of vertices in `G` is `BadFive` if it is injective, forms a 2-regular tournament
on 5 vertices, and all 5 vertices have identical adjacency to every vertex outside the 5-tuple. -/
private def BadFive {V : Type*} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (g : Fin 5 → V) : Prop :=
  Function.Injective g ∧
  (∀ i : Fin 5, (Finset.univ.filter (fun j : Fin 5 => G.Adj (g j) (g i))).card = 2) ∧
  (∀ w : V, (∀ i : Fin 5, w ≠ g i) → ∀ i j : Fin 5, G.Adj (g i) w ↔ G.Adj (g j) w)

/-- Uniqueness of `BadFive` in each coordinate: fixing 4 coordinates leaves at most 1 bad value
for the 5th coordinate. -/
private lemma badFive_unique {V : Type*} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (i : Fin 5) (g : Fin 5 → V) (y z : V)
    (hy : BadFive G (Function.update g i y)) (hz : BadFive G (Function.update g i z)) :
    y = z := by
  by_contra hyz
  have hz_out : ∀ j : Fin 5, z ≠ Function.update g i y j := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [Ne.symm hyz]
    · rw [Function.update_of_ne hji]
      intro hEq
      have h1 : Function.update g i z j = Function.update g i z i := by
        rw [Function.update_of_ne hji, Function.update_self, ← hEq]
      exact hji (hz.1 h1)
  let j0 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
  have hj0_ne : j0 ≠ i := by
    intro h
    have hval : (i.1 + 1) % 5 = i.1 := congrArg Fin.val h
    omega
  have hall_same : ∀ j : Fin 5, j ≠ i → (G.Adj (g j) z ↔ G.Adj (g j0) z) := by
    intro j hji
    have htw := hy.2.2 z hz_out j j0
    rwa [Function.update_of_ne hji, Function.update_of_ne hj0_ne] at htw
  have hcard2 := hz.2.1 i
  rw [Function.update_self] at hcard2
  by_cases hdir : G.Adj (g j0) z
  · have hset : Finset.univ.filter (fun j : Fin 5 => G.Adj (Function.update g i z j) z) =
        Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hadj hji
        subst hji
        rw [Function.update_self] at hadj
        exact hG.1 z hadj
      · intro hji
        rw [Function.update_of_ne hji]
        exact (hall_same j hji).mpr hdir
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard2
    omega
  · have hset : Finset.univ.filter (fun j : Fin 5 => G.Adj (Function.update g i z j) z) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact hG.1 z
      · rw [Function.update_of_ne hji]
        exact fun h => hdir ((hall_same j hji).mp h)
    rw [hset, Finset.card_empty] at hcard2
    omega

/-- Embed a tree `D` on `m` vertices rooted at `r ↦ v0` into a digraph `G` of minimum semidegree
`d ≥ m`, avoiding a predicate `Bad : (Fin 5 → V) → Prop` that is unique in every coordinate,
on 5 distinct vertices `u : Fin 5 → W` disjoint from `r`. -/
private lemma exists_core_embedding_pinned_avoid_five :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) (u : Fin 5 → W),
          Function.Injective u → (∀ i : Fin 5, u i ≠ r) →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d →
          (∀ v : V, d ≤ (Finset.univ.filter (fun x : V => G.Adj v x)).card ∧
                    d ≤ (Finset.univ.filter (fun x : V => G.Adj x v)).card) →
          ∀ (Bad : (Fin 5 → V) → Prop),
            (∀ (i : Fin 5) (g : Fin 5 → V) (y z : V),
              Bad (Function.update g i y) → Bad (Function.update g i z) → y = z) →
            ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧
              ¬ Bad (fun i => f (u i)) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r u hu_inj hu_ne_r V _ _ G _ hirr d hmd hdeg Bad hBad_uniq v0
    classical
    by_cases hm' : m' = 0
    · subst hm'
      have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨u 0, r, hu_ne_r 0⟩
      omega
    · obtain ⟨T, hT, hO⟩ := hD
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]
        omega
      let r' : S := ⟨r, Ne.symm hlr⟩
      let p' : S := ⟨p, hpl_ne⟩
      -- Helper to extend any injective `f' : D' →g G` with `f' r' = v0` using a chosen `v ∈ cand`
      have extend_fn : ∀ (f' : D' →g G), Function.Injective f' → f' r' = v0 →
          ∀ (v : V), v ∉ Finset.univ.image (fun x : S => f' x) →
            (D.Adj p l → G.Adj (f' p') v) → (D.Adj l p → G.Adj v (f' p')) →
            ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧
              f l = v ∧ ∀ x : S, f x.1 = f' x := by
        intro f' hf'_inj hf'_r0 v hv_not hv_out hv_in
        let f_fun : W → V := fun x => if hx : x = l then v else f' ⟨x, hx⟩
        have hfl : f_fun l = v := by simp [f_fun]
        have hfS : ∀ x : S, f_fun x.1 = f' x := fun x => by
          have hne : x.1 ≠ l := x.2
          simp only [f_fun, dif_neg hne]
        have hf_hom : ∀ {a b : W}, D.Adj a b → G.Adj (f_fun a) (f_fun b) := by
          intro a b hab
          by_cases ha : a = l
          · rw [ha] at hab ⊢
            have hb_eq : b = p := hl_uniq b (hO.1 l b hab)
            subst hb_eq
            rw [hfl, hfS p']
            exact hv_in hab
          · by_cases hb : b = l
            · rw [hb] at hab ⊢
              have ha_eq : a = p := hl_uniq a (hO.1 a l hab).symm
              subst ha_eq
              rw [hfl, hfS p']
              exact hv_out hab
            · rw [hfS ⟨a, ha⟩, hfS ⟨b, hb⟩]
              exact f'.map_adj' hab
        have hf_inj : Function.Injective f_fun := by
          intro a b hEq
          by_cases ha : a = l <;> by_cases hb : b = l
          · rw [ha, hb]
          · rw [ha, hfl, hfS ⟨b, hb⟩] at hEq
            exact (hv_not (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨b, hb⟩ : S)))).elim
          · rw [hb, hfl, hfS ⟨a, ha⟩] at hEq
            exact (hv_not (hEq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨a, ha⟩ : S)))).elim
          · rw [hfS ⟨a, ha⟩, hfS ⟨b, hb⟩] at hEq
            exact congrArg Subtype.val (hf'_inj hEq)
        exact ⟨⟨f_fun, hf_hom⟩, hf_inj, by change f_fun r' = v0; rw [hfS r']; exact hf'_r0, hfl, hfS⟩
      by_cases hex_i : ∃ i : Fin 5, u i = l
      · -- `l = u i`: embed `D'` without Bad avoidance, then pick `v` avoiding the unique bad value
        obtain ⟨i0, hi0⟩ := hex_i
        obtain ⟨f', hf'_inj, hf'_r0⟩ := embeds_rooted_of_minDeg_ge m' (by omega) D' hcardS
          ⟨T.induce S, hT', hO'⟩ r' G hirr d (by omega) hdeg v0
        let img : Finset V := Finset.univ.image (fun x : S => f' x)
        have himg_card : img.card = m' := by
          rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
        obtain ⟨cand, hcand_card, hcand_all⟩ :=
          leaf_ext_digraph_cand_ge_two hO hTlp (by omega) hmd G hirr hdeg img himg_card (f' p')
            (Finset.mem_image_of_mem _ (Finset.mem_univ p'))
        let g0 : Fin 5 → V := fun j => if hj : u j = l then v0 else f' ⟨u j, hj⟩
        let bad : Finset V := cand.filter (fun x => Bad (Function.update g0 i0 x))
        have hbad_le : bad.card ≤ 1 :=
          card_le_one_of_all_eq bad fun y hy z hz =>
            hBad_uniq i0 g0 y z (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
        obtain ⟨v, hv_cand, hv_not_bad⟩ := pick_from_cand_avoid_one hcand_card hbad_le
        have hv_notBad : ¬ Bad (Function.update g0 i0 v) := fun h =>
          hv_not_bad (Finset.mem_filter.mpr ⟨hv_cand, h⟩)
        obtain ⟨hv_ni, hv_out, hv_in⟩ := hcand_all v hv_cand
        obtain ⟨f, hf_inj, hf_r0, hfl, hfS⟩ :=
          extend_fn f' hf'_inj hf'_r0 v hv_ni hv_out hv_in
        refine ⟨f, hf_inj, hf_r0, ?_⟩
        have hfun_eq : (fun j : Fin 5 => f (u j)) = Function.update g0 i0 v := by
          ext j
          by_cases hji : j = i0
          · subst hji
            rw [Function.update_self, hi0, hfl]
          · have huj_ne : u j ≠ l := fun h => hji (hu_inj (h.trans hi0.symm))
            rw [Function.update_of_ne hji]
            dsimp only [g0]
            rw [dif_neg huj_ne, hfS ⟨u j, huj_ne⟩]
        rwa [hfun_eq]
      · -- `l ∉ range u`: embed `D'` inductively avoiding `Bad`, then extend to `l` arbitrarily
        push Not at hex_i
        let u' : Fin 5 → S := fun i => ⟨u i, hex_i i⟩
        have hu'_inj : Function.Injective u' := fun i j h => hu_inj (congrArg Subtype.val h)
        have hu'_ne_r : ∀ i : Fin 5, u' i ≠ r' := fun i h => hu_ne_r i (congrArg Subtype.val h)
        obtain ⟨f', hf'_inj, hf'_r0, hf'_notBad⟩ := ih (by omega) D' hcardS
          ⟨T.induce S, hT', hO'⟩ r' u' hu'_inj hu'_ne_r G hirr d (by omega) hdeg Bad hBad_uniq v0
        let img : Finset V := Finset.univ.image (fun x : S => f' x)
        have himg_card : img.card = m' := by
          rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
        obtain ⟨cand, hcand_card, hcand_all⟩ :=
          leaf_ext_digraph_cand_ge_two hO hTlp (by omega) hmd G hirr hdeg img himg_card (f' p')
            (Finset.mem_image_of_mem _ (Finset.mem_univ p'))
        obtain ⟨v, hv_cand⟩ := Finset.card_pos.mp (by omega : 0 < cand.card)
        obtain ⟨hv_ni, hv_out, hv_in⟩ := hcand_all v hv_cand
        obtain ⟨f, hf_inj, hf_r0, _, hfS⟩ :=
          extend_fn f' hf'_inj hf'_r0 v hv_ni hv_out hv_in
        refine ⟨f, hf_inj, hf_r0, ?_⟩
        have hfun_eq : (fun j : Fin 5 => f (u j)) = (fun j : Fin 5 => f' (u' j)) := by
          ext j; exact hfS (u' j)
        rwa [hfun_eq]

/-- Balanced singleton-parent case: `L.card = 10`, `Kplus = 5`, `Kminus = 5`, `kp + km ≤ 1`,
and `n - 5 ≤ deg⁺, deg⁻`. -/
lemma embeds_alpha_four_balanced_five_five {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 5 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 5 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hk10 : (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card = 10)
    (hPureSing :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card +
                  (Lset.filter (fun l => D.Adj l p)).card ≤ 1)
    (hKplus5 :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      (∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card) = 5) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  change Lset.card = 10 at hk10
  change ∀ p ∈ Cset, kp p + km p ≤ 1 at hPureSing
  change (∑ p ∈ Cset, kp p) = 5 at hKplus5
  have hKminus5 : (∑ q ∈ Cset, km q) = 5 := by omega
  let k := Lset.card
  let m := Cset.card
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hm_ge10 : 10 ≤ m := by
    have hle : Lset.card ≤ Cset.card := by
      calc Lset.card = ∑ p ∈ Cset, (kp p + km p) := hpart
        _ ≤ ∑ _p ∈ Cset, 1 := Finset.sum_le_sum fun p hp => hPureSing p hp
        _ = Cset.card := by simp
    omega
  have hn_ge20 : 20 ≤ n := by omega
  -- Pick `r0 ∈ Cset` with `km r0 = 1` (hence `kp r0 = 0`)
  have hex_r0 : ∃ r0 ∈ Cset, 1 ≤ km r0 := by
    by_contra h0
    push Not at h0
    have hs0 : ∑ q ∈ Cset, km q = 0 := Finset.sum_eq_zero fun q hq => by have := h0 q hq; omega
    omega
  obtain ⟨r0, hr0C, hr0_m1⟩ := hex_r0
  have hr0_p0 : kp r0 = 0 := by have := hPureSing r0 hr0C; omega
  -- Enumerate `Cplus = {p ∈ Cset | 1 ≤ kp p}` (size 5) as `u : Fin 5 → Csub`
  let Csub := ({w : W | T.degree w ≠ 1} : Set W)
  let r0_sub : Csub := ⟨r0, (hC_iff r0).mp hr0C⟩
  have hc_ne : Nonempty Csub := ⟨r0_sub⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph Csub := ⟨fun a b => D.Adj a.val b.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce Csub, hTc, fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card Csub = m := Fintype.card_of_subtype Cset (fun w => hC_iff w)
  let Cplus : Finset W := Cset.filter (fun p => 1 ≤ kp p)
  have hCplus_card : Cplus.card = 5 := by
    rw [Finset.card_filter]
    have hcongr : (∑ p ∈ Cset, if 1 ≤ kp p then 1 else 0) = ∑ p ∈ Cset, kp p :=
      Finset.sum_congr rfl fun p hp => by have := hPureSing p hp; split_ifs <;> omega
    rw [hcongr, hKplus5]
  let eCplus : Fin 5 ≃ Cplus :=
    (Finset.equivFinOfCardEq hCplus_card).symm
  let u : Fin 5 → Csub := fun i => ⟨(eCplus i).1, (hC_iff _).mp (Finset.mem_filter.mp (eCplus i).2).1⟩
  have hu_inj : Function.Injective u := fun i j h => by
    have h1 : (u i).1 = (u j).1 := congrArg Subtype.val h
    exact eCplus.injective (Subtype.ext h1)
  have hu_ne_r0 : ∀ i : Fin 5, u i ≠ r0_sub := fun i h => by
    have h1 : 1 ≤ kp (u i).1 := (Finset.mem_filter.mp (eCplus i).2).2
    have h2 : (u i).1 = r0 := congrArg Subtype.val h
    rw [h2] at h1; omega
  have hu_mem_Cplus : ∀ p : Csub, 1 ≤ kp p.1 → ∃ i : Fin 5, u i = p := by
    intro p hp
    have hp_mem : p.1 ∈ Cplus := Finset.mem_filter.mpr ⟨(hC_iff p.1).mpr p.2, hp⟩
    refine ⟨eCplus.symm ⟨p.1, hp_mem⟩, Subtype.ext ?_⟩
    simp [u]
  -- Embed `Dc` rooted at `r0_sub ↦ v0` (with `inDeg_G(v0) ≥ n - 1`) avoiding `BadFive` on `u`
  obtain ⟨v0, hv0_in⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
  obtain ⟨f, hf_inj, hf_r0, hNotBad⟩ := exists_core_embedding_pinned_avoid_five
    m (by omega) Dc hcard_core hDc r0_sub u hu_inj hu_ne_r0
    G hG.1 (n - 5) (by omega) hSemi (BadFive G) (badFive_unique hG) v0
  let fc : Csub → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun x => G.Adj x (fc (parent l)))
  have hsplit_out : ∀ p : Csub,
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun x hxF hxU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxF).1).2 (Finset.mem_filter.mp hxU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : Csub,
      (F.filter (fun x => G.Adj x (fc p))).card + (used.filter (fun x => G.Adj x (fc p))).card =
        (Finset.univ.filter (fun x => G.Adj x (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun x => G.Adj x (fc p))) (used.filter (fun x => G.Adj x (fc p))) :=
      Finset.disjoint_left.mpr fun x hxF hxU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxF).1).2 (Finset.mem_filter.mp hxU).1
    have hunion : F.filter (fun x => G.Adj x (fc p)) ∪ used.filter (fun x => G.Adj x (fc p)) =
        Finset.univ.filter (fun x => G.Adj x (fc p)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : Csub,
      (used.filter (G.Adj (fc p))).card + (used.filter (fun x => G.Adj x (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  -- Verify Hall's Marriage Condition on `Lsub → F`
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra hviol
    push Not at hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ 10 := by
      have := Finset.card_le_univ S; rw [hLsub_card] at this; omega
    set U_S : Finset V := S.biUnion choices
    -- Every leaf in `S` has at least `k - 4 = 6` choices in `F`, so `U_S.card ≥ 6`, `S.card ≥ 7`
    have hUS_ge6 : 6 ≤ U_S.card := by
      obtain ⟨l, hlS⟩ := hSne
      have hsub : choices l ⊆ U_S := Finset.subset_biUnion_of_mem choices hlS
      have hle := Finset.card_le_card hsub
      by_cases hout : isOut l
      · have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, hout, ↓reduceIte]
        have hs1 := hsplit_out (parent l)
        have hs2 := hused_deg (parent l)
        have hs3 := (hSemi (fc (parent l))).1
        omega
      · have hch : (choices l).card = (F.filter (fun x => G.Adj x (fc (parent l)))).card := by
          simp only [choices, hout, ↓reduceIte]
        have hs1 := hsplit_in (parent l)
        have hs2 := hused_deg (parent l)
        have hs3 := (hSemi (fc (parent l))).2
        omega
    -- Split `S = Splus ⊔ Sminus`
    let Splus := S.filter isOut
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card :=
      Finset.card_filter_add_card_filter_not isOut
    -- Since `kp + km ≤ 1`, `parent` is injective on `Splus` and `Sminus`
    have hpar_inj_all : ∀ l1 l2 : Lsub, parent l1 = parent l2 → l1 = l2 := by
      intro l1 l2 hpar
      by_contra hne
      have hpC : (parent l1).val ∈ Cset := (hC_iff _).mpr (parent l1).property
      have hsub_pair : ({l1.val, l2.val} : Finset W) ⊆
          Lset.filter (fun z => D.Adj (parent l1).val z) ∪
          Lset.filter (fun z => D.Adj z (parent l1).val) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp only [Finset.mem_union, Finset.mem_filter, (hL_iff l1.val).mpr l1.property, true_and]
          exact (adj_or_rev_orient hO (hparent l1)).symm
        · simp only [Finset.mem_union, Finset.mem_filter, (hL_iff l2.val).mpr l2.property, true_and]
          rw [hpar]
          exact (adj_or_rev_orient hO (hparent l2)).symm
      have hcard2 : ({l1.val, l2.val} : Finset W).card = 2 :=
        Finset.card_pair (fun h => hne (Subtype.ext h))
      have hle := (Finset.card_le_card hsub_pair).trans (Finset.card_union_le _ _)
      have hps := hPureSing (parent l1).val hpC
      dsimp only [kp, km] at hps
      omega
    -- `r0_sub` cannot be the parent of any in-leaf in `S` (since `inDeg(v0) ≥ n - 1` ⇒ `choices.card ≥ 10`)
    have hno_r0_in : ∀ l ∈ Sminus, parent l ≠ r0_sub := by
      intro l hlSm hpar
      have hlS : l ∈ S := (Finset.mem_filter.mp hlSm).1
      have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
      have hsub : choices l ⊆ U_S := Finset.subset_biUnion_of_mem choices hlS
      have hle := Finset.card_le_card hsub
      have hch : (choices l).card = (F.filter (fun x => G.Adj x v0)).card := by
        simp only [choices, hlNout, ↓reduceIte, hpar, fc, hf_r0]
      have hs1 := hsplit_in r0_sub
      have hs2 := hused_deg r0_sub
      simp only [fc, hf_r0] at hs1 hs2
      omega
    -- Therefore `Sminus.card ≤ 4` and `Splus.card ≤ 5`
    have hSm_le4 : Sminus.card ≤ 4 := by
      let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
      rw [← Finset.card_map embL]
      have hsub : Sminus.map embL ⊆ (Cset.erase r0).biUnion (fun q => Lset.filter (fun z => D.Adj z q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val :=
          (adj_or_rev_orient hO (hparent l)).resolve_right hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_erase.mpr
            ⟨fun h => hno_r0_in l hlSm (Subtype.ext h), (hC_iff _).mpr (parent l).property⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      have h1 : (Sminus.map embL).card ≤ ∑ q ∈ Cset.erase r0, km q :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 := Finset.add_sum_erase Cset km hr0C
      omega
    let Pplus : Finset V := Splus.image (fun l => fc (parent l))
    let Pminus : Finset V := Sminus.image (fun l => fc (parent l))
    have hPp_card : Pplus.card = Splus.card :=
      Finset.card_image_of_injective Splus (fun _ _ h => hpar_inj_all _ _ (hfc_inj h))
    have hPm_card : Pminus.card = Sminus.card :=
      Finset.card_image_of_injective Sminus (fun _ _ h => hpar_inj_all _ _ (hfc_inj h))
    have hPp_sub_used : Pplus ⊆ used := fun x hx => by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem fc (Finset.mem_univ _)
    have hPm_sub_used : Pminus ⊆ used := fun x hx => by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem fc (Finset.mem_univ _)
    -- Every `x ∈ Pplus` has `inDeg_{used}(x) ≤ U_S.card - 6`
    have hPp_in_le : ∀ x ∈ Pplus, (used.filter (fun y => G.Adj y x)).card ≤ U_S.card - 6 := by
      intro x hx
      obtain ⟨l, hlSp, rfl⟩ := Finset.mem_image.mp hx
      have hlS : l ∈ S := (Finset.mem_filter.mp hlSp).1
      have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
      have hsub : choices l ⊆ U_S := Finset.subset_biUnion_of_mem choices hlS
      have hle := Finset.card_le_card hsub
      have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
        simp only [choices, hlOut, ↓reduceIte]
      have hs1 := hsplit_out (parent l)
      have hs2 := hused_deg (parent l)
      have hs3 := (hSemi (fc (parent l))).1
      omega
    -- Every `x ∈ Pminus` has `outDeg_{used}(x) ≤ U_S.card - 6`
    have hPm_out_le : ∀ x ∈ Pminus, (used.filter (G.Adj x)).card ≤ U_S.card - 6 := by
      intro x hx
      obtain ⟨l, hlSm, rfl⟩ := Finset.mem_image.mp hx
      have hlS : l ∈ S := (Finset.mem_filter.mp hlSm).1
      have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
      have hsub : choices l ⊆ U_S := Finset.subset_biUnion_of_mem choices hlS
      have hle := Finset.card_le_card hsub
      have hch : (choices l).card = (F.filter (fun y => G.Adj y (fc (parent l)))).card := by
        simp only [choices, hlNout, ↓reduceIte]
      have hs1 := hsplit_in (parent l)
      have hs2 := hused_deg (parent l)
      have hs3 := (hSemi (fc (parent l))).2
      omega
    -- Tournament averaging on `Pplus` and `Pminus`
    have hPp_avg : Pplus.card * (Pplus.card - 1) ≤ 2 * Pplus.card * (U_S.card - 6) := by
      have h1 := two_mul_sum_inDeg_finset hG Pplus
      have h2 : ∑ x ∈ Pplus, (Pplus.filter (fun y => G.Adj y x)).card ≤
          ∑ x ∈ Pplus, (used.filter (fun y => G.Adj y x)).card :=
        Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hPp_sub_used)
      have h3 : ∑ x ∈ Pplus, (used.filter (fun y => G.Adj y x)).card ≤
          ∑ _x ∈ Pplus, (U_S.card - 6) := Finset.sum_le_sum hPp_in_le
      simp only [Finset.sum_const, smul_eq_mul] at h3
      linarith
    have hPm_avg : Pminus.card * (Pminus.card - 1) ≤ 2 * Pminus.card * (U_S.card - 6) := by
      have h1 := two_mul_sum_outDeg_finset hG Pminus
      have h2 : ∑ x ∈ Pminus, (Pminus.filter (G.Adj x)).card ≤
          ∑ x ∈ Pminus, (used.filter (G.Adj x)).card :=
        Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hPm_sub_used)
      have h3 : ∑ x ∈ Pminus, (used.filter (G.Adj x)).card ≤
          ∑ _x ∈ Pminus, (U_S.card - 6) := Finset.sum_le_sum hPm_out_le
      simp only [Finset.sum_const, smul_eq_mul] at h3
      linarith
    have hPp_le_bound : Pplus.card ≤ 2 * (U_S.card - 6) + 1 := by
      rcases Nat.eq_zero_or_pos Pplus.card with h0 | hpos
      · omega
      · have : Pplus.card * (Pplus.card - 1) ≤ Pplus.card * (2 * (U_S.card - 6)) := by linarith
        have := Nat.le_of_mul_le_mul_left this hpos
        omega
    have hPm_le_bound : Pminus.card ≤ 2 * (U_S.card - 6) + 1 := by
      rcases Nat.eq_zero_or_pos Pminus.card with h0 | hpos
      · omega
      · have : Pminus.card * (Pminus.card - 1) ≤ Pminus.card * (2 * (U_S.card - 6)) := by linarith
        have := Nat.le_of_mul_le_mul_left this hpos
        omega
    -- Also `Splus.card ≤ 5` (since `Kplus = 5`)
    have hSp_le5 : Splus.card ≤ 5 := by
      have hsub : Splus.image parent ⊆ Finset.univ.image u := by
        intro p hp
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_image.mp hp
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        have hpos : 1 ≤ kp (parent l).val := Finset.card_pos.mpr
          ⟨l.val, Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩⟩
        obtain ⟨i, hi⟩ := hu_mem_Cplus (parent l) hpos
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      have h1 : (Splus.image parent).card = Splus.card :=
        Finset.card_image_of_injective Splus hpar_inj_all
      have h2 := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    -- Arithmetic forces `S.card = 9`, `U_S.card = 8`, `Splus.card = 5`, `Sminus.card = 4`!
    have hUS_eq8 : U_S.card = 8 := by omega
    have hSp_eq5 : Splus.card = 5 := by omega
    -- Therefore `Pplus = univ.image (fc ∘ u)` (all 5 out-leaf parents!)
    have hPp_eq_img : Pplus = Finset.univ.image (fun i : Fin 5 => fc (u i)) := by
      apply eq_of_subset_of_card_ge
      · intro x hx
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_image.mp hx
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        have hpos : 1 ≤ kp (parent l).val := Finset.card_pos.mpr
          ⟨l.val, Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩⟩
        obtain ⟨i, hi⟩ := hu_mem_Cplus (parent l) hpos
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [hi]⟩
      · rw [hPp_card, hSp_eq5,
          Finset.card_image_of_injective Finset.univ (f := fun i : Fin 5 => fc (u i)) (hfc_inj.comp hu_inj),
          Finset.card_univ, Fintype.card_fin]
    -- Equality in `hPp_avg` forces `inDeg_{Pplus}(x) = 2` and `inDeg_{used}(x) = 2` for every `x ∈ Pplus`!
    have hsum_in_Pp : ∑ x ∈ Pplus, (Pplus.filter (fun y => G.Adj y x)).card = 10 := by
      have h1 := two_mul_sum_inDeg_finset hG Pplus
      rw [hPp_card, hSp_eq5] at h1
      omega
    have hPp_eq2 : ∀ x ∈ Pplus,
        (Pplus.filter (fun y => G.Adj y x)).card = 2 ∧
        (used.filter (fun y => G.Adj y x)).card = 2 := by
      have hle_each : ∀ x ∈ Pplus, (Pplus.filter (fun y => G.Adj y x)).card ≤ 2 := fun x hx =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hPp_sub_used))
          (by have := hPp_in_le x hx; omega)
      have hsum_eq : ∑ x ∈ Pplus, (Pplus.filter (fun y => G.Adj y x)).card = ∑ _x ∈ Pplus, 2 := by
        simp [hsum_in_Pp, hPp_card, hSp_eq5]
      intro x hx
      have h1 : (Pplus.filter (fun y => G.Adj y x)).card = 2 := by
        by_contra hne
        have hlt : (Pplus.filter (fun y => G.Adj y x)).card < 2 := lt_of_le_of_ne (hle_each x hx) hne
        have hsum_lt : ∑ y ∈ Pplus, (Pplus.filter (fun z => G.Adj z y)).card < ∑ _y ∈ Pplus, 2 :=
          Finset.sum_lt_sum hle_each ⟨x, hx, hlt⟩
        omega
      have h2_ge : 2 ≤ (used.filter (fun y => G.Adj y x)).card :=
        h1 ▸ Finset.card_le_card (Finset.filter_subset_filter _ hPp_sub_used)
      have h2_le : (used.filter (fun y => G.Adj y x)).card ≤ 2 := by
        have := hPp_in_le x hx; omega
      exact ⟨h1, by omega⟩
    -- Deduce `BadFive G (fun i => fc (u i))`, contradicting `hNotBad`!
    apply hNotBad
    refine ⟨hfc_inj.comp hu_inj, fun i => ?_, fun w hw i j => ?_⟩
    · have hi_mem : fc (u i) ∈ Pplus := hPp_eq_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have h2 := (hPp_eq2 (fc (u i)) hi_mem).1
      have hbij : (Finset.univ.filter (fun j : Fin 5 => G.Adj (fc (u j)) (fc (u i)))).card =
          (Pplus.filter (fun y => G.Adj y (fc (u i)))).card := by
        rw [← Finset.card_image_of_injective _ (hfc_inj.comp hu_inj)]
        congr 1; ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hPp_eq_img]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hj⟩
        · rintro ⟨⟨j, rfl⟩, hj⟩; exact ⟨j, hj, rfl⟩
      rw [hbij, h2]
    · -- For every `p ∈ Splus`, `F.filter (G.Adj (fc (parent p))) = U_S` and every `y ∈ used \ Pplus` loses to `fc (parent p)`!
      have hchar : ∀ k0 : Fin 5, G.Adj (fc (u k0)) w ↔ (w ∈ used ∨ w ∈ U_S) := by
        intro k0
        have hk0_mem : fc (u k0) ∈ Pplus := hPp_eq_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k0)
        obtain ⟨lk, hlkSp, hlk_eq⟩ := Finset.mem_image.mp hk0_mem
        have hlkS : lk ∈ S := (Finset.mem_filter.mp hlkSp).1
        have hlkOut : isOut lk := (Finset.mem_filter.mp hlkSp).2
        have hpar_eq : parent lk = u k0 := hfc_inj hlk_eq
        have hsub_US : F.filter (G.Adj (fc (u k0))) ⊆ U_S := by
          have h1 : choices lk ⊆ U_S := Finset.subset_biUnion_of_mem choices hlkS
          simpa only [choices, hlkOut, ↓reduceIte, hpar_eq] using h1
        have h2 := hPp_eq2 (fc (u k0)) hk0_mem
        have hs1 := hsplit_out (u k0)
        have hs2 := hused_deg (u k0)
        have hs3 := (hSemi (fc (u k0))).1
        have hF_eq_US : F.filter (G.Adj (fc (u k0))) = U_S :=
          eq_of_subset_of_card_ge hsub_US (by omega)
        have hused_in_eq : Pplus.filter (fun y => G.Adj y (fc (u k0))) =
            used.filter (fun y => G.Adj y (fc (u k0))) :=
          eq_of_subset_of_card_ge (Finset.filter_subset_filter _ hPp_sub_used) (by omega)
        have hw_not_Pp : w ∉ Pplus := by
          rw [hPp_eq_img]; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro r hr; exact hw r hr.symm
        by_cases hwu : w ∈ used
        · simp only [hwu, true_or, iff_true]
          rcases adj_or_rev_tourn hG (Ne.symm (hw k0)) with hfwd | hrev
          · exact hfwd
          · exfalso
            have hw_in : w ∈ used.filter (fun y => G.Adj y (fc (u k0))) :=
              Finset.mem_filter.mpr ⟨hwu, hrev⟩
            rw [← hused_in_eq] at hw_in
            exact hw_not_Pp (Finset.mem_filter.mp hw_in).1
        · have hwF : w ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwu⟩
          simp only [hwu, false_or]
          rw [← hF_eq_US, Finset.mem_filter]
          exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
      rw [hchar i, hchar j]
  -- Apply Hall's Marriage Theorem to extend `fc` to all of `W`
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := fun l => by
    have hm := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at hm
      exact (Finset.mem_sdiff.mp hm.1).2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at hm
      exact (Finset.mem_sdiff.mp hm.1).2
  let g_fun : W → V := fun w =>
    if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g_fun, fun {a b} hab => ?_⟩, fun a b hEq => ?_⟩
  · by_cases ha : T.degree a = 1 <;> by_cases hb : T.degree b = 1
    · exfalso
      have ha_sub : (⟨a, ha⟩ : Lsub).val = a := rfl
      have hpa := hparent ⟨a, ha⟩
      have hnb : (T.neighborFinset a).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ha
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hnb
      have hb_eq : b = p := Finset.mem_singleton.mp (hp ▸ (SimpleGraph.mem_neighborFinset T a b).mpr (hO.1 a b hab))
      have hp_eq : (parent ⟨a, ha⟩).val = p :=
        Finset.mem_singleton.mp (hp ▸ (SimpleGraph.mem_neighborFinset T a _).mpr hpa)
      exact (parent ⟨a, ha⟩).property (hp_eq.symm ▸ hb_eq.symm ▸ hb)
    · simp only [g_fun, ha, hb, ↓reduceDIte]
      have hpa := hparent ⟨a, ha⟩
      have hnb : (T.neighborFinset a).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact ha
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hnb
      have hb_eq : b = p := Finset.mem_singleton.mp (hp ▸ (SimpleGraph.mem_neighborFinset T a b).mpr (hO.1 a b hab))
      have hp_eq : (parent ⟨a, ha⟩).val = p :=
        Finset.mem_singleton.mp (hp ▸ (SimpleGraph.mem_neighborFinset T a _).mpr hpa)
      have hpar_eq : parent ⟨a, ha⟩ = ⟨b, hb⟩ := Subtype.ext (hp_eq.trans hb_eq.symm)
      have hnotOut : ¬ isOut ⟨a, ha⟩ := by
        intro ho
        have hba : D.Adj b a := by simpa only [isOut, hpar_eq] using ho
        exact (hO.2 b a (hO.1 b a hba)).mp hba hab
      have hm := hgL_mem ⟨a, ha⟩
      simp only [choices, hnotOut, ↓reduceIte, hpar_eq, Finset.mem_filter] at hm
      exact hm.2
    · simp only [g_fun, ha, hb, ↓reduceDIte]
      have hpb := hparent ⟨b, hb⟩
      have hnb : (T.neighborFinset b).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hb
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hnb
      have ha_eq : a = p := Finset.mem_singleton.mp (hp ▸ (SimpleGraph.mem_neighborFinset T b a).mpr (hO.1 a b hab).symm)
      have hp_eq : (parent ⟨b, hb⟩).val = p :=
        Finset.mem_singleton.mp (hp ▸ (SimpleGraph.mem_neighborFinset T b _).mpr hpb)
      have hpar_eq : parent ⟨b, hb⟩ = ⟨a, ha⟩ := Subtype.ext (hp_eq.trans ha_eq.symm)
      have hOut : isOut ⟨b, hb⟩ := by simpa only [isOut, hpar_eq] using hab
      have hm := hgL_mem ⟨b, hb⟩
      simp only [choices, hOut, ↓reduceIte, hpar_eq, Finset.mem_filter] at hm
      exact hm.2
    · simp only [g_fun, ha, hb, ↓reduceDIte]
      exact f.map_adj' (show Dc.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
  · by_cases ha : T.degree a = 1 <;> by_cases hb : T.degree b = 1
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hEq
      exact (hgL_F ⟨a, ha⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ (⟨b, hb⟩ : Csub)))).elim
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hEq
      exact (hgL_F ⟨b, hb⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ (⟨a, ha⟩ : Csub)))).elim
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)

end SumnerAlphaFourSingleton

theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn W _ _ D _ hW hD
  dsimp only
  intro hcore2 V _ _ G _ hV hG ⟨hk10, hPureSing, hSemi⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  change 10 ≤ Lset.card at hk10
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) :=
    SumnerAlphaFourSingleton.leaf_partition_sum D hW hD hcore2
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  have hPure : ∀ p ∈ Cset, kp p + km p ≤ 1 := fun p hp => by
    have := hPureSing p hp
    simpa only [kp, km] using this
  have hSemi4 : ∀ v : V, n - 1 - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                         n - 1 - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v; simpa [Nat.sub_sub] using hSemi v
  by_cases hbal : Lset.card = 10 ∧ (∑ p ∈ Cset, kp p) = 5
  · exact SumnerAlphaFourSingleton.embeds_alpha_four_balanced_five_five hn D hW hD G hV hG hSemi
      hcore2 hbal.1 hPure hbal.2
  · have hex_pos : ∀ f : W → ℕ, 1 ≤ ∑ p ∈ Cset, f p → ∃ r0 ∈ Cset, 1 ≤ f r0 := by
      intro f hf
      by_contra h0
      push Not at h0
      have hs0 : ∑ p ∈ Cset, f p = 0 := Finset.sum_eq_zero fun p hp => by have := h0 p hp; omega
      omega
    have pin_out : ∀ r0 ∈ Cset, 1 ≤ kp r0 →
        min 5 ((∑ p ∈ Cset, kp p) - 1) + min 5 (∑ q ∈ Cset, km q) < Lset.card - 1 →
        SumnerUniversalTournamentConjecture.Embeds D G := by
      intro r0 hr0C hr0_1 hlt1
      refine SumnerAlphaFourSingleton.embeds_of_master_hall_criterion (a := 4) hn (by decide) D hW hD
        G hV hG hSemi4 (by change 4 ≤ Lset.card; omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
      dsimp only
      intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ hMAp hMAm
      change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
      by_cases hd0 : d = 0
      · subst hd0
        have hom := SumnerAlphaFourSingleton.disjoint_omission_out Cset Aplus Aminus kp km
          hAp hAm hDisj hr0C (hr0_not rfl)
        have hkm0 : km r0 = 0 := by have := hPure r0 hr0C; omega
        omega
      · have hAp_card : Aplus.card ≤ 7 - 2 * d :=
          SumnerAlphaFourSingleton.card_le_seven_sub_two_mul hd hMAp
        have hAm_card : Aminus.card ≤ 7 - 2 * d :=
          SumnerAlphaFourSingleton.card_le_seven_sub_two_mul hd hMAm
        have hs1_card : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
          calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => by
                have := hPure p (hAp hp); omega
            _ = Aplus.card := by simp
        have hs2_card : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
          calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => by
                have := hPure q (hAm hq); omega
            _ = Aminus.card := by simp
        by_cases hd1 : d = 1
        · subst hd1
          have hAp_er : Aplus ⊆ Cset.erase r0 := fun x hx =>
            Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAp hx⟩
          have hs1_tot : ∑ p ∈ Aplus, kp p ≤ (∑ p ∈ Cset, kp p) - 1 := by
            have hle := Finset.sum_le_sum_of_subset (f := kp) hAp_er
            have her := Finset.add_sum_erase Cset kp hr0C
            omega
          have hs2_tot : ∑ q ∈ Aminus, km q ≤ ∑ q ∈ Cset, km q :=
            Finset.sum_le_sum_of_subset hAm
          omega
        · omega
    have pin_in : ∀ r0 ∈ Cset, 1 ≤ km r0 →
        min 5 (∑ p ∈ Cset, kp p) + min 5 ((∑ q ∈ Cset, km q) - 1) < Lset.card - 1 →
        SumnerUniversalTournamentConjecture.Embeds D G := by
      intro r0 hr0C hr0_1 hlt1
      refine SumnerAlphaFourSingleton.embeds_of_master_hall_criterion (a := 4) hn (by decide) D hW hD
        G hV hG hSemi4 (by change 4 ≤ Lset.card; omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
      dsimp only
      intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ hMAp hMAm
      change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
      by_cases hd0 : d = 0
      · subst hd0
        have hom := SumnerAlphaFourSingleton.disjoint_omission_in Cset Aplus Aminus kp km
          hAp hAm hDisj hr0C (hr0_not rfl)
        have hkp0 : kp r0 = 0 := by have := hPure r0 hr0C; omega
        omega
      · have hAp_card : Aplus.card ≤ 7 - 2 * d :=
          SumnerAlphaFourSingleton.card_le_seven_sub_two_mul hd hMAp
        have hAm_card : Aminus.card ≤ 7 - 2 * d :=
          SumnerAlphaFourSingleton.card_le_seven_sub_two_mul hd hMAm
        have hs1_card : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
          calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => by
                have := hPure p (hAp hp); omega
            _ = Aplus.card := by simp
        have hs2_card : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
          calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => by
                have := hPure q (hAm hq); omega
            _ = Aminus.card := by simp
        by_cases hd1 : d = 1
        · subst hd1
          have hAm_er : Aminus ⊆ Cset.erase r0 := fun x hx =>
            Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAm hx⟩
          have hs2_tot : ∑ q ∈ Aminus, km q ≤ (∑ q ∈ Cset, km q) - 1 := by
            have hle := Finset.sum_le_sum_of_subset (f := km) hAm_er
            have her := Finset.add_sum_erase Cset km hr0C
            omega
          have hs1_tot : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset, kp p :=
            Finset.sum_le_sum_of_subset hAp
          omega
        · omega
    by_cases huse_out : 1 ≤ (∑ p ∈ Cset, kp p) ∧
        min 5 ((∑ p ∈ Cset, kp p) - 1) + min 5 (∑ q ∈ Cset, km q) < Lset.card - 1
    · obtain ⟨r0, hr0C, hr0_1⟩ := hex_pos kp huse_out.1
      exact pin_out r0 hr0C hr0_1 huse_out.2
    · have hkm_pos : 1 ≤ ∑ q ∈ Cset, km q := by omega
      have hlt_in : min 5 (∑ p ∈ Cset, kp p) + min 5 ((∑ q ∈ Cset, km q) - 1) < Lset.card - 1 := by
        omega
      obtain ⟨r0, hr0C, hr0_1⟩ := hex_pos km hkm_pos
      exact pin_in r0 hr0C hr0_1 hlt_in
