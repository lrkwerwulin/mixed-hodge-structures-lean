import CodexAIGCNativeFiniteFreeExtendedResolution
import CodexAIGCNativeFiniteFreeGlobalSectionsComparison
import CodexAIGCNativeComplexFunctorExtendIso

/-! Actual: the finite-free derived scalar comparison is the
homology of the actual canonical Gamma mate on an actual extended injective
resolution, transported through genuine acyclic-resolution computation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

def finiteFreeDerivedGlobalSectionsIso
    (A : NativeModuleSheaves.ModuleSheaf R X) (n : ℕ) :
    (ModuleCat.extendScalars f).obj
        ((NativeModuleSheaves.nativeDerivedGlobalSections R X n).obj A) ≅
      (NativeModuleSheaves.nativeDerivedGlobalSections S X n).obj ((extend X f).obj A) := by
  let T := ModuleCat.extendScalars f
  let GR := NativeModuleSheaves.nativeGlobalSections R X
  let GS := NativeModuleSheaves.nativeGlobalSections S X
  let I := NativeModuleSheaves.nativeInjectiveResolution R X A
  let E := extendedInjectiveResolutionNat X f A
  let HN := HomologicalComplex.homologyFunctor (ModuleCat S) (.up ℕ) n
  let HZ := HomologicalComplex.homologyFunctor (ModuleCat S) (.up ℤ) (n : ℤ)
  letI := moduleExtension_preservesSmallLimits f b
  letI : T.Additive := Functor.additive_of_preserves_binary_products T
  letI : T.PreservesHomology :=
    ((Functor.exact_tfae T).out 3 2).mp
      (show PreservesFiniteLimits T ∧ PreservesFiniteColimits T from
        ⟨inferInstance, inferInstance⟩)
  letI := globalSectionsScalarComparisonNat_isIso X f b
  let c := (NatIso.mapHomologicalComplex
    (asIso (globalSectionsScalarComparisonNat X f)) (.up ℕ)).app I.cocomplex
  let eZ : (((GS.mapHomologicalComplex (.up ℤ)).obj
      (extendedInjectiveResolutionBounded X f A).obj).homology (n : ℤ)) ≅
      (((GS.mapHomologicalComplex (.up ℕ)).obj E).homology n) :=
    HZ.mapIso (NativeModuleSheaves.nativeFunctorMapComplexExtendIso GS E
      ComplexShape.embeddingUpNat) ≪≫
      ((GS.mapHomologicalComplex (.up ℕ)).obj E).extendHomologyIso
        ComplexShape.embeddingUpNat (show (n : ℤ) = (n : ℤ) from rfl)
  exact T.mapIso (I.isoRightDerivedObj GR n) ≪≫
    (mappedCohomologyIso T ((GR.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) n).symm ≪≫
    HN.mapIso c ≪≫ eZ.symm ≪≫ (extendedInjectiveResolutionComputedIso X f b A n).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients


