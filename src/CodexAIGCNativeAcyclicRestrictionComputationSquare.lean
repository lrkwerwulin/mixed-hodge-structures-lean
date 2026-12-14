import CodexAIGCNativeAcyclicReplacementComputationSquare
import CodexAIGCNativeFlatDerivedRestrictionCohomology

/-! Actual: actual flat restriction commutes with B.18 computation on
acyclic complexes, including the genuine sections restriction dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
local instance : (ModuleCat.restrictScalars.{0,0,0} f).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars f)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars f) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars f) from ⟨inferInstance, inferInstance⟩)

lemma flatRestrictHypercohomologyIso_acyclic_square (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf S X))
    (hC : ∀ i, NativeGlobalSectionsAcyclic S X (C.obj.X i))
    (hRC : ∀ i, NativeGlobalSectionsAcyclic R X ((restrictPlus X f C).obj.X i))
    (n : ℤ) :
    (flatRestrictHypercohomologyIso X f hf C n).hom ≫
        (ModuleCat.restrictScalars f).map (nativeAcyclicHypercohomologyComputedIso S X C hC n).hom =
      (nativeAcyclicHypercohomologyComputedIso R X (restrictPlus X f C) hRC n).hom ≫
        homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
          (.up ℤ)).app C.obj).hom n ≫
        (mappedCohomologyIso (ModuleCat.restrictScalars f)
          (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj C.obj) n).hom := by
  let T := restrict X f
  let U := ModuleCat.restrictScalars f
  let GR := nativeGlobalSections R X
  let GS := nativeGlobalSections S X
  let I := nativePlusInjectiveComplex S X C
  let J := (T.mapHomologicalComplex (.up ℤ)).obj I
  let a := nativeComplexInjectiveReplacementι S X C.obj (nativePlusLowerBound S X C)
  let u := (T.mapHomologicalComplex (.up ℤ)).map a
  letI : T.PreservesInjectiveObjects := nativeFlatRestriction_preservesInjectiveObjects X f hf
  letI : CochainComplex.IsStrictlyGE J (nativePlusLowerBound S X C - 1) := inferInstance
  letI (j : ℤ) : Injective (J.X j) := by change Injective (T.obj (I.X j)); infer_instance
  letI : CochainComplex.IsKInjective J :=
    CochainComplex.isKInjective_of_injective J (nativePlusLowerBound S X C - 1)
  letI : QuasiIso u := by dsimp only [u]; infer_instance
  let v := (GS.mapHomologicalComplex (.up ℤ)).map a
  letI : QuasiIso v := nativeGlobalSectionsReplacementArrow_quasiIso S X C hC
  let c := homologyMap v n
  letI : IsIso (U.map c) := inferInstance
  have hS : (nativeAcyclicHypercohomologyComputedIso S X C hC n).hom ≫ c =
      (nativeHypercohomologyComputedIso S X C n).hom := by
    change (nativeHypercohomologyComputedIso S X C n).hom ≫
      (asIso c).inv ≫ c = _
    simp
  have hR := nativeAcyclicHypercohomologyComputedIso_anyReplacement R X
    (restrictPlus X f C) hRC J u n
  have he := congrArg (fun t => homologyMap t n)
    ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).hom.naturality a)
  simp only [homologyMap_comp] at he
  have hm := mappedCohomologyIso_naturality U v n
  apply (cancel_mono (U.map c)).mp
  simp only [Category.assoc]
  rw [← U.map_comp, hS]
  have hl : (flatRestrictHypercohomologyIso X f hf C n).hom ≫
      U.map (nativeHypercohomologyComputedIso S X C n).hom =
    (nativeHypercohomologyAnyReplacementIso R X (restrictPlus X f C) J u n).hom ≫
      homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
        (.up ℤ)).app I).hom n ≫
      (mappedCohomologyIso U ((GS.mapHomologicalComplex (.up ℤ)).obj I) n).hom := by
    simp [flatRestrictHypercohomologyIso, U, J, u, a, I, T, GS, Category.assoc]
  rw [hl, ← hR]
  have h₁ := congrArg (fun t =>
    (nativeAcyclicHypercohomologyComputedIso R X (restrictPlus X f C) hRC n).hom ≫ t ≫
      (mappedCohomologyIso U ((GS.mapHomologicalComplex (.up ℤ)).obj I) n).hom) he
  have h₂ := congrArg (fun t =>
    (nativeAcyclicHypercohomologyComputedIso R X (restrictPlus X f C) hRC n).hom ≫
      homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
        (.up ℤ)).app C.obj).hom n ≫ t) hm
  simp only [Category.assoc] at h₁ h₂
  convert h₁.trans h₂ using 1; rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients


