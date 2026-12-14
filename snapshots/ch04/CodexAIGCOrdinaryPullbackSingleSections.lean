import CodexAIGCCoefficientContinuousCore
import CodexAIGCNativeBoundedBelowResolutionAdditive
import CodexAIGCModuleSheafProductDecomposition

/-! The original ordinary pullback for a closed inclusion is the cohomology
of its actual constant-sheaf unit, followed by the direct-image comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.OrdinaryPullbackSingleSections
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open CoefficientContinuousCore

variable (R : Type) [CommRing R]

private def homology (T : TopCat) (n : ℤ) : CochainComplex.Plus (ModuleSheaf R T) ⥤ ModuleCat R :=
  (CochainComplex.Plus.quasiIso (ModuleSheaf R T)).Q ⋙ nativeHypercohomologyFunctor R T n

private instance (T : TopCat) (n : ℤ) : (homology R T n).Additive := by
  letI : (nativeGlobalSections R T).Additive := Functor.additive_of_preserves_binary_products _
  let Q := (CochainComplex.Plus.quasiIso (ModuleSheaf R T)).Q
  let N := nativeComplexDerivedGlobalSections R T
  let H := HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n
  let GN := nativeBoundedBelowGlobalSectionsFunctor R T
  haveI : (GN ⋙ H).Additive := by dsimp only [GN, H]; infer_instance
  change (Q ⋙ N ⋙ H).Additive
  exact Functor.additive_of_iso
    ((Functor.isoWhiskerRight (nativeComplexDerivedGlobalSectionsFactors R T) H).symm ≪≫
      Functor.associator Q N H)

private def single (T : TopCat) : ModuleSheaf R T ⥤ CochainComplex.Plus (ModuleSheaf R T) where
  obj A := ⟨(HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).obj A, ⟨0, inferInstance⟩⟩
  map f := ⟨(HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).map f⟩
  map_id A := by
    apply ObjectProperty.hom_ext
    exact (HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).map_id A
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).map_comp f g

private instance (T : TopCat) : (single R T).Additive where
  map_add := by
    intro A B f g
    apply ObjectProperty.hom_ext
    exact (HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).map_add

/-- Derived global sections in degree n on sheaves viewed in degree zero. -/
def cohomology (T : TopCat) (n : ℤ) : ModuleSheaf R T ⥤ ModuleCat R :=
  single R T ⋙ homology R T n

instance (T : TopCat) (n : ℤ) : (cohomology R T n).Additive := by
  dsimp only [cohomology]
  infer_instance

private def directImageSingle {S T : TopCat} (f : S ⟶ T) :
    directImagePlus R f (constantPlus R S) ≅
      (single R T).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S)) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  let K := directImagePlus R f (constantPlus R S)
  let L := (single R T).obj (F.obj (constantSheaf R S))
  let e : K.obj ≅ L.obj := HomologicalComplex.Hom.isoOfComponents (fun n => by
    by_cases hn : n = 0
    · subst n
      exact F.mapIso (singleObjXSelf (.up ℤ) 0 (constantSheaf R S)) ≪≫
        (singleObjXSelf (.up ℤ) 0 (F.obj (constantSheaf R S))).symm
    · exact (F.map_isZero (isZero_single_obj_X (.up ℤ) 0 (constantSheaf R S) n hn)).iso
        (isZero_single_obj_X (.up ℤ) 0 (F.obj (constantSheaf R S)) n hn)) (by
      intro i j hij
      obtain rfl : j = i+1 := hij.symm
      have hz : K.obj.d i (i+1) = 0 := by
        change (directImageComplex R f (constantComplex R S)).d i (i+1) = 0
        simp only [directImageComplex, CochainComplex.of_d, constantComplex, single_obj_d]
        exact F.map_zero _ _
      have hz' : L.obj.d i (i+1) = 0 := by simp only [L, single, single_obj_d]
      rw [hz, hz', comp_zero, zero_comp])
  refine ⟨⟨e.hom⟩, ⟨e.inv⟩, ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    exact e.hom_inv_id
  · apply ObjectProperty.hom_ext
    exact e.inv_hom_id

private theorem unit_single {S T : TopCat} (f : S ⟶ T) :
    (ObjectProperty.homMk (complexUnit R f) : constantPlus R T ⟶ directImagePlus R f (constantPlus R S)) ≫
        (directImageSingle R f).hom = (single R T).map (sheafUnit R f) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    change (complexUnit R f).f 0 ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map (singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).hom ≫
        (singleObjXSelf (.up ℤ) 0 ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S))).inv =
      ((HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).map (sheafUnit R f)).f 0
    rw [complexUnit_zero, single_map_f_self]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    rw [(TopCat.Sheaf.pushforward (ModuleCat R) f).map_id, Category.id_comp]
  · exact (isZero_single_obj_X (.up ℤ) 0 (constantSheaf R T) n hn).eq_of_src _ _

/-- With an exact direct-image comparison, the projection of the constant-sheaf
unit induces the original pullback, up to the canonical cohomology isomorphism. -/
def comparison {S T : TopCat} (f : S ⟶ T)
    (h : QuasiIso (directImageToDerived R f (constantPlus R S))) (n : ℤ) :
    (cohomology R T n).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S)) ≅
      ordinaryCohomology R S n :=
  (homology R T n).mapIso (directImageSingle R f).symm ≪≫
    directImageHyperIso R f (constantPlus R S) h n

theorem pullback_eq {S T : TopCat} (f : S ⟶ T)
    (h : QuasiIso (directImageToDerived R f (constantPlus R S))) (n : ℤ) :
    pullback R f n = (cohomology R T n).map (sheafUnit R f) ≫ (comparison R f h n).hom := by
  let u : constantPlus R T ⟶ directImagePlus R f (constantPlus R S) := ⟨complexUnit R f⟩
  let v := directImageToDerivedPlus R f (constantPlus R S)
  let H := homology R T n
  let e := (directImageSingle R f)
  change H.map (u ≫ v) ≫ (derivedDirectImageHyperIso R f (constantPlus R S) n).hom =
    H.map ((single R T).map (sheafUnit R f)) ≫ H.map e.inv ≫
      H.map v ≫ (derivedDirectImageHyperIso R f (constantPlus R S) n).hom
  rw [← unit_single R f]
  change H.map (u ≫ v) ≫ _ = H.map (u ≫ e.hom) ≫ H.map e.inv ≫ H.map v ≫ _
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc e.hom e.inv, e.hom_inv_id, H.map_id, Category.id_comp]

end CodexAIGC.OrdinaryPullbackSingleSections
