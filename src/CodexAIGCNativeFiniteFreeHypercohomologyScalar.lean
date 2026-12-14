import CodexAIGCNativeFiniteFreeComplexReplacement
import CodexAIGCNativeFiniteFreeGlobalSectionsComparison
import CodexAIGCNativeFiniteFreeDerivedCanonicalSquare

/-! Actual: genuine finite-free scalar comparison for
all bounded-below sheaf complexes, fixed by the actual canonical Gamma mate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))


local instance : (ModuleCat.extendScalars.{0,0,0} f).Additive := by
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (ModuleCat.extendScalars.{0,0,0} f)
  exact Functor.additive_of_preservesBinaryBiproducts _

include b

def finiteFreeMappedIntegerCohomologyIso
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :
    (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj K).homology n ≅
      (ModuleCat.extendScalars f).obj (K.homology n) := by
  letI := moduleExtension_preservesSmallLimits f b
  letI : (ModuleCat.extendScalars f).PreservesHomology :=
    ((Functor.exact_tfae (ModuleCat.extendScalars f)).out 3 2).mp
      (show PreservesFiniteLimits (ModuleCat.extendScalars f) ∧
        PreservesFiniteColimits (ModuleCat.extendScalars f) from
        ⟨inferInstance, inferInstance⟩)
  exact mappedCohomologyIso (ModuleCat.extendScalars f) K n

def finiteFreeHypercohomologyScalarIso
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (ModuleCat.extendScalars f).obj ((nativeHypercohomologyFunctor R X n).obj
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj C)) ≅
      (nativeHypercohomologyFunctor S X n).obj
        ((CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.obj
          ((extendPlusFunctor X f).obj C)) := by
  let T := ModuleCat.extendScalars f
  let GR := nativeGlobalSections R X
  let I := nativePlusInjectiveComplex R X C
  let H := homologyFunctor (ModuleCat S) (.up ℤ) n
  letI := moduleExtension_preservesSmallLimits f b
  letI : T.PreservesHomology :=
    ((Functor.exact_tfae T).out 3 2).mp
      (show PreservesFiniteLimits T ∧ PreservesFiniteColimits T from
        ⟨inferInstance, inferInstance⟩)
  letI := globalSectionsScalarComparisonNat_isIso X f b
  let mate := (NatIso.mapHomologicalComplex
    (asIso (globalSectionsScalarComparisonNat X f)) (.up ℤ)).app I
  exact T.mapIso (nativeHypercohomologyComputedIso R X C n) ≪≫
    (finiteFreeMappedIntegerCohomologyIso f b ((GR.mapHomologicalComplex (.up ℤ)).obj I) n).symm ≪≫
    H.mapIso mate ≪≫ (finiteFreeExtendedComplexComputedIso X f b C n).symm

lemma finiteFreeHypercohomologyScalarIso_canonical_resolution_square
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (finiteFreeHypercohomologyScalarIso X f b C n).hom ≫
        (finiteFreeExtendedComplexComputedIso X f b C n).hom =
      (ModuleCat.extendScalars f).map (nativeHypercohomologyComputedIso R X C n).hom ≫
        (finiteFreeMappedIntegerCohomologyIso f b
          (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
            (nativePlusInjectiveComplex R X C)) n).inv ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (globalSectionsScalarComparisonNat X f)
            (.up ℤ)).app (nativePlusInjectiveComplex R X C)) n := by
  letI := moduleExtension_preservesSmallLimits f b
  letI : (ModuleCat.extendScalars f).PreservesHomology :=
    ((Functor.exact_tfae (ModuleCat.extendScalars f)).out 3 2).mp
      (show PreservesFiniteLimits (ModuleCat.extendScalars f) ∧
        PreservesFiniteColimits (ModuleCat.extendScalars f) from
        ⟨inferInstance, inferInstance⟩)
  simp [finiteFreeHypercohomologyScalarIso, Category.assoc]
  rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients






