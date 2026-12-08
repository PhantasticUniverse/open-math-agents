import OMAStatements.S_mo_241921

namespace OMA241921Proof

open OMA.S_mo_241921 CategoryTheory CategoryTheory.Limits Opposite

universe v u w z

private lemma holds_comp_coyoneda {D : Type u} [Category.{v} D]
    {C : Type z} [Category.{v} C] (F : D ⥤ C) (X : C)
    (a : Atom.{v, u, w} D) (ha : a.Holds F) :
    a.Holds (F ⋙ coyoneda.obj (op X)) := by
  cases a with
  | equation f g =>
    simp only [Atom.Holds] at ha ⊢
    simp [ha]
  | mono f =>
    simp only [Atom.Holds] at ha ⊢
    have : Mono (F.map f) := ha
    rw [CategoryTheory.mono_iff_injective]
    intro h₁ h₂ h
    exact (cancel_mono (F.map f)).mp h
  | iso f =>
    simp only [Atom.Holds] at ha ⊢
    have : IsIso (F.map f) := ha
    exact (coyoneda.obj (op X)).map_isIso (F.map f)
  | limit K c =>
    simp only [Atom.Holds] at ha ⊢
    obtain ⟨hc⟩ := ha
    exact ⟨isLimitOfPreserves (coyoneda.obj (op X)) hc⟩
  | factor f s =>
    simp only [Atom.Holds] at ha ⊢
    rcases ha with ⟨hmono, t, ht⟩
    have : Mono (F.map s) := hmono
    refine ⟨?_, ?_⟩
    · rw [CategoryTheory.mono_iff_injective]
      intro h₁ h₂ h
      exact (cancel_mono (F.map s)).mp h
    · refine ⟨(coyoneda.obj (op X)).map t, ?_⟩
      change (coyoneda.obj (op X)).map t ≫ (coyoneda.obj (op X)).map (F.map s) =
        (coyoneda.obj (op X)).map (F.map f)
      rw [← Functor.map_comp, ht]

private lemma holds_of_forall_coyoneda {D : Type u} [Category.{v} D]
    {C : Type z} [Category.{v} C] (F : D ⥤ C)
    (a : Atom.{v, u, w} D) (h : ∀ X : C, a.Holds (F ⋙ coyoneda.obj (op X))) :
    a.Holds F := by
  cases a with
  | @equation A B f g =>
    simp only [Atom.Holds] at h ⊢
    have hA := ConcreteCategory.congr_hom (h (F.obj A)) (𝟙 (F.obj A))
    simpa using hA
  | @mono A B f =>
    simp only [Atom.Holds] at h ⊢
    refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
    have hZ := (CategoryTheory.mono_iff_injective _).mp (h Z)
    exact hZ hg
  | @iso A B f =>
    simp only [Atom.Holds] at h ⊢
    have hB : IsIso ((coyoneda.obj (op (F.obj B))).map (F.map f)) := h (F.obj B)
    have hA : IsIso ((coyoneda.obj (op (F.obj A))).map (F.map f)) := h (F.obj A)
    let invB := inv ((coyoneda.obj (op (F.obj B))).map (F.map f))
    let g : F.obj B ⟶ F.obj A := invB (𝟙 (F.obj B))
    have hgf : g ≫ F.map f = 𝟙 (F.obj B) := by
      change ((invB ≫ (coyoneda.obj (op (F.obj B))).map (F.map f)) (𝟙 (F.obj B))) = 𝟙 (F.obj B)
      rw [IsIso.inv_hom_id]
      rfl
    have hfg : F.map f ≫ g = 𝟙 (F.obj A) := by
      have hinj := (CategoryTheory.mono_iff_injective _).mp
        (inferInstance : Mono ((coyoneda.obj (op (F.obj A))).map (F.map f)))
      apply hinj
      change (F.map f ≫ g) ≫ F.map f = 𝟙 (F.obj A) ≫ F.map f
      rw [Category.assoc, hgf, Category.comp_id, Category.id_comp]
    exact ⟨⟨g, hfg, hgf⟩⟩
  | @limit J _ K c =>
    simp only [Atom.Holds] at h ⊢
    have hlim : ∀ X : C, IsLimit ((F ⋙ coyoneda.obj (op X)).mapCone c) :=
      fun X => (h X).some
    let toCone : ∀ s : Cone (K ⋙ F), Cone (K ⋙ F ⋙ coyoneda.obj (op s.pt)) := fun s =>
      { pt := PUnit.{v + 1}
        π := {
          app := fun j => TypeCat.ofHom (fun _ => s.π.app j)
          naturality := fun j j' u => by
            ext _
            simpa using s.π.naturality u
        } }
    refine ⟨{
      lift := fun s => ((hlim s.pt).lift (toCone s)) PUnit.unit
      fac := fun s j => by
        have hfac := ConcreteCategory.congr_hom ((hlim s.pt).fac (toCone s) j) PUnit.unit
        simpa [toCone] using hfac
      uniq := fun s m hm => by
        have huniq := ConcreteCategory.congr_hom
          ((hlim s.pt).uniq (toCone s) (TypeCat.ofHom (fun _ => m)) (fun j => by
            ext _
            simpa [toCone] using hm j)) PUnit.unit
        simpa [toCone] using huniq
    }⟩
  | @factor A S B f s =>
    simp only [Atom.Holds] at h ⊢
    refine ⟨⟨fun {Z} g₁ g₂ hg => ?_⟩, ?_⟩
    · have hZ := (CategoryTheory.mono_iff_injective _).mp (h Z).1
      exact hZ hg
    · obtain ⟨t, ht⟩ := (h (F.obj A)).2
      refine ⟨t (𝟙 (F.obj A)), ?_⟩
      have ht' := ConcreteCategory.congr_hom ht (𝟙 (F.obj A))
      simpa using ht'

private lemma main_proof : type_of% @OMA.S_mo_241921.main := by
  intro D _ premises conclusions hType C _ F hprem a ha
  apply holds_of_forall_coyoneda F a
  intro X
  exact hType (F ⋙ coyoneda.obj (op X)) (fun p hp => holds_comp_coyoneda F X p (hprem p hp)) a ha

end OMA241921Proof

theorem OMA.solution : type_of% @OMA.S_mo_241921.main :=
  OMA241921Proof.main_proof
