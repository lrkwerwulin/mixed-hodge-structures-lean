import CodexAIGCNativeFiniteFreeExtensionAcyclicity
import CodexAIGCNativeSheafAugmentedComparison
import CodexAIGCNativeAcyclicHypercohomologyComputation

/-! Actual: a genuine extended chosen injective replacement
has Gamma-acyclic terms, and B.18 computes its actual hypercohomology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def finiteFreeInjectivePlus (C : CochainComplex.Plus (ModuleSheaf R X)) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨nativePlusInjectiveComplex R X C,
    ⟨nativePlusLowerBound R X C - 1, inferInstance⟩⟩

def finiteFreeInjectivePlusArrow (C : CochainComplex.Plus (ModuleSheaf R X)) :
    C ⟶ finiteFreeInjectivePlus X C :=
  ObjectProperty.homMk (nativeComplexInjectiveReplacementι R X C.obj
    (nativePlusLowerBound R X C))

variable {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

lemma finiteFreeExtendedInjectivePlusArrow_quasiIso
    (C : CochainComplex.Plus (ModuleSheaf R X)) :
    QuasiIso (((extendPlusFunctor X f).map (finiteFreeInjectivePlusArrow X C)).hom) := by
  letI := nativeExtension_preservesHomology X f b
  change QuasiIso (((extend X f).mapHomologicalComplex (.up ℤ)).map
    (nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C)))
  infer_instance

lemma finiteFreeExtendedInjectivePlusTerm_acyclic
    (C : CochainComplex.Plus (ModuleSheaf R X)) (i : ℤ) :
    NativeGlobalSectionsAcyclic S X
      (((extendPlusFunctor X f).obj (finiteFreeInjectivePlus X C)).obj.X i) := by
  intro n
  exact extendedInjective_higherGamma_isZero X f b
    ((nativePlusInjectiveComplex R X C).X i) n

def finiteFreeExtendedComplexComputedIso
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (nativeHypercohomologyFunctor S X n).obj
        ((CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.obj
          ((extendPlusFunctor X f).obj C)) ≅
      (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
        (((extendPlusFunctor X f).obj (finiteFreeInjectivePlus X C)).obj)).homology n := by
  let a := (extendPlusFunctor X f).map (finiteFreeInjectivePlusArrow X C)
  let Q := (CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q
  letI : QuasiIso a.hom := finiteFreeExtendedInjectivePlusArrow_quasiIso X f b C
  letI : IsIso (Q.map a) := (plusLocalization_inverts X S) a (show QuasiIso a.hom from inferInstance)
  exact (nativeHypercohomologyFunctor S X n).mapIso (asIso (Q.map a)) ≪≫
    nativeAcyclicHypercohomologyComputedIso S X
      ((extendPlusFunctor X f).obj (finiteFreeInjectivePlus X C))
      (finiteFreeExtendedInjectivePlusTerm_acyclic X f b C) n

end CodexAIGC.MixedHodge.NativeSheafCoefficients


