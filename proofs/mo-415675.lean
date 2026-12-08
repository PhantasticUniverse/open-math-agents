import OMAStatements.S_mo_415675

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits OMA.S_mo_415675

namespace OMA_mo_415675_Helper

universe u₀ u vD uD vE uE

private noncomputable def compApp
    {C₀ : Type u₀} {C : Type u} [SmallCategory C₀] [SmallCategory C]
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
    (Q : C₀ ⥤ C) (F : D ⥤ E)
    [∀ X : C₀ ⥤ D, Q.HasLeftKanExtension X]
    [∀ X : C₀ ⥤ E, Q.HasLeftKanExtension X]
    (X : C₀ ⥤ D) :
    Q.leftKanExtension (X ⋙ F) ⟶ Q.leftKanExtension X ⋙ F :=
  (comparison Q F).app X

private lemma comparison_app_fac
    {C₀ : Type u₀} {C : Type u} [SmallCategory C₀] [SmallCategory C]
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
    (Q : C₀ ⥤ C) (F : D ⥤ E)
    [∀ X : C₀ ⥤ D, Q.HasLeftKanExtension X]
    [∀ X : C₀ ⥤ E, Q.HasLeftKanExtension X]
    (X : C₀ ⥤ D) :
    Q.leftKanExtensionUnit (X ⋙ F) ≫ whiskerLeft Q (compApp Q F X) =
      whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator Q (Q.leftKanExtension X) F).hom := by
  have h := unit_mateEquiv_symm (Q.lanAdjunction D) (Q.lanAdjunction E) (rightSquare Q F) X
  simpa [compApp, comparison, rightSquare, lanAdjunction, lanUnit, lan,
    homEquivOfIsLeftKanExtension] using h.symm

private lemma comparison_app_eq_desc
    {C₀ : Type u₀} {C : Type u} [SmallCategory C₀] [SmallCategory C]
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
    (Q : C₀ ⥤ C) (F : D ⥤ E)
    [∀ X : C₀ ⥤ D, Q.HasLeftKanExtension X]
    [∀ X : C₀ ⥤ E, Q.HasLeftKanExtension X]
    (X : C₀ ⥤ D) :
    compApp Q F X =
      descOfIsLeftKanExtension (Q.leftKanExtension (X ⋙ F)) (Q.leftKanExtensionUnit (X ⋙ F))
        (Q.leftKanExtension X ⋙ F)
        (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator Q (Q.leftKanExtension X) F).hom) := by
  apply hom_ext_of_isLeftKanExtension (Q.leftKanExtension (X ⋙ F)) (Q.leftKanExtensionUnit (X ⋙ F))
  rw [comparison_app_fac, descOfIsLeftKanExtension_fac]

end OMA_mo_415675_Helper

theorem OMA.solution : type_of% @OMA.S_mo_415675.main := by
  intro C₀ C _ _ D _ E _ Q F _ _
  have hiff : IsIso (comparison Q F) ↔
      ∀ X : C₀ ⥤ D,
        (Q.leftKanExtension X ⋙ F).IsLeftKanExtension
          (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    constructor
    · intro hiso X
      have : IsIso (OMA_mo_415675_Helper.compApp Q F X) := hiso X
      exact isLeftKanExtension_of_iso
        (asIso (OMA_mo_415675_Helper.compApp Q F X))
        (Q.leftKanExtensionUnit (X ⋙ F))
        (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom)
        (OMA_mo_415675_Helper.comparison_app_fac Q F X)
    · intro hLKE X
      have := hLKE X
      change IsIso (OMA_mo_415675_Helper.compApp Q F X)
      rw [OMA_mo_415675_Helper.comparison_app_eq_desc Q F X]
      have heq : descOfIsLeftKanExtension (Q.leftKanExtension (X ⋙ F))
          (Q.leftKanExtensionUnit (X ⋙ F)) (Q.leftKanExtension X ⋙ F)
          (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom) =
        (leftKanExtensionUnique (Q.leftKanExtension (X ⋙ F)) (Q.leftKanExtensionUnit (X ⋙ F))
          (Q.leftKanExtension X ⋙ F)
          (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom)).hom := by
        apply hom_ext_of_isLeftKanExtension (Q.leftKanExtension (X ⋙ F))
          (Q.leftKanExtensionUnit (X ⋙ F))
        simp [descOfIsLeftKanExtension_fac, leftKanExtensionUnique]
      rw [heq]
      exact Iso.isIso_hom _
  refine ⟨hiff, ?_⟩
  intro hpt hpres
  rw [hiff]
  intro X
  have : Q.HasPointwiseLeftKanExtension X := hpt X
  have : ∀ c : C, PreservesColimit (CostructuredArrow.proj Q c ⋙ X) F := hpres X
  have : F.PreservesPointwiseLeftKanExtension X Q := fun c =>
    preservesPointwiseLeftKanExtensionAtOfPreservesColimit F X Q c
  have : F.PreservesLeftKanExtension X Q :=
    preservesPointwiseLKEOfHasPointwiseAndPreservesPointwise F X Q
  exact PreservesLeftKanExtension.preserves (G := F) (F := X) (L := Q)
    (Q.leftKanExtension X) (Q.leftKanExtensionUnit X)
