import CodexAIGCCoefficientInjectiveLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CoefficientComputationNormalization
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat.{0}) (σ : R →+* S) (hσ : σ.Flat)
local instance : (nativeGlobalSections R X).Additive := Functor.additive_of_preserves_binary_products _
local instance : (nativeGlobalSections S X).Additive := Functor.additive_of_preserves_binary_products _
local instance : (ModuleCat.restrictScalars.{0,0,0} σ).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars σ)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars σ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars σ) from ⟨inferInstance,inferInstance⟩)

def sectionsIso (D : CochainComplex.Plus (ModuleSheaf S X)) :
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
      (CoefficientInjectiveLift.restrictedChosen X σ D).obj) ≅
    (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj
      (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj (nativePlusInjectiveComplex S X D))) :=
  (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X σ) (.up ℤ)).app (nativePlusInjectiveComplex S X D)

theorem flat_computed (D : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    letI := CoefficientInjectiveLift.restricted_kInjective X σ hσ D
    (flatRestrictHypercohomologyIso X σ hσ D n).hom ≫
      (ModuleCat.restrictScalars σ).map (nativeHypercohomologyComputedIso S X D n).hom =
    (nativeHypercohomologyAnyReplacementIso R X (restrictPlus X σ D)
      (CoefficientInjectiveLift.restrictedChosen X σ D).obj
      (CoefficientInjectiveLift.restrictedAugmentation X σ D).hom n).hom ≫
      homologyMap (sectionsIso X σ D).hom n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj (nativePlusInjectiveComplex S X D)) n).hom := by
  dsimp only [flatRestrictHypercohomologyIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

theorem mate_adjoint (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) (n : ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _)
      (sourceLinearSheafHypercohomologyMate X σ hσ (.direct p) n) =
      (hypercohomologyComparisonFunctor X R n).map p ≫ (flatRestrictHypercohomologyIso X σ hσ D n).hom := by
  unfold sourceLinearSheafHypercohomologyMate
  rw [Equiv.apply_symm_apply,Comparison.PseudoMorphism.realize_direct]

theorem normalized (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) (n : ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _)
      (sourceLinearSheafHypercohomologyMate X σ hσ (.direct p) n) ≫
        (ModuleCat.restrictScalars σ).map (nativeHypercohomologyComputedIso S X D n).hom =
    (nativeHypercohomologyComputedIso R X C n).hom ≫
      homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (CoefficientInjectiveLift.lift X σ hσ C D p).hom) n ≫
      homologyMap (sectionsIso X σ D).hom n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj (nativePlusInjectiveComplex S X D)) n).hom := by
  letI := CoefficientInjectiveLift.restricted_kInjective X σ hσ D
  let IR := NativeStrictReplacementComparison.chosenPlus R X C
  let JS := CoefficientInjectiveLift.restrictedChosen X σ D
  let aR := NativeStrictReplacementComparison.augmentation R X C
  let aS := CoefficientInjectiveLift.restrictedAugmentation X σ D
  let c := CoefficientInjectiveLift.lift X σ hσ C D p
  have hs := congrArg (fun m => m.hom) (CoefficientInjectiveLift.square X σ hσ C D p)
  have hn := nativeHypercohomologyAnyReplacementIso_naturality R X p IR.obj JS.obj aR.hom aS.hom c.hom hs.symm n
  have he := NativeStrictReplacementNormalization.self R X C n
  change nativeHypercohomologyAnyReplacementIso R X C IR.obj aR.hom n =
    nativeHypercohomologyComputedIso R X C n at he
  rw [he] at hn
  change (hypercohomologyComparisonFunctor X R n).map p ≫
    (nativeHypercohomologyAnyReplacementIso R X (restrictPlus X σ D)
      (CoefficientInjectiveLift.restrictedChosen X σ D).obj
      (CoefficientInjectiveLift.restrictedAugmentation X σ D).hom n).hom =
    (nativeHypercohomologyComputedIso R X C n).hom ≫
      homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (CoefficientInjectiveLift.lift X σ hσ C D p).hom) n at hn
  rw [mate_adjoint,Category.assoc,flat_computed,← Category.assoc,← Category.assoc,hn]
  simp only [Category.assoc]

end CodexAIGC.CoefficientComputationNormalization
