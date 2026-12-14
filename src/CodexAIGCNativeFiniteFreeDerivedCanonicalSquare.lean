import CodexAIGCNativeFiniteFreeDerivedGlobalSections

/-! Actual: an explicit chain-level computation square fixes
the derived finite-free isomorphism to the canonical scalar mate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

local instance : (ModuleCat.extendScalars f).Additive := by
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (ModuleCat.extendScalars f)
  exact Functor.additive_of_preservesBinaryBiproducts _

variable {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

def extendedResolutionSectionsNatHomologyIso
    (A : NativeModuleSheaves.ModuleSheaf R X) (n : ℕ) :
    (((NativeModuleSheaves.nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
      (extendedInjectiveResolutionBounded X f A).obj).homology (n : ℤ) ≅
    (((NativeModuleSheaves.nativeGlobalSections S X).mapHomologicalComplex (.up ℕ)).obj
      (extendedInjectiveResolutionNat X f A)).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat S) (.up ℤ) (n : ℤ)).mapIso
    (NativeModuleSheaves.nativeFunctorMapComplexExtendIso
      (NativeModuleSheaves.nativeGlobalSections S X) (extendedInjectiveResolutionNat X f A)
      ComplexShape.embeddingUpNat) ≪≫
    (((NativeModuleSheaves.nativeGlobalSections S X).mapHomologicalComplex (.up ℕ)).obj
      (extendedInjectiveResolutionNat X f A)).extendHomologyIso
      ComplexShape.embeddingUpNat (show (n : ℤ) = (n : ℤ) from rfl)

def finiteFreeMappedCohomologyIso
    (K : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℕ)).obj K).homology n ≅
      (ModuleCat.extendScalars f).obj (K.homology n) := by
  letI := moduleExtension_preservesSmallLimits f b
  letI : (ModuleCat.extendScalars f).PreservesHomology :=
    ((Functor.exact_tfae (ModuleCat.extendScalars f)).out 3 2).mp
      (show PreservesFiniteLimits (ModuleCat.extendScalars f) ∧
        PreservesFiniteColimits (ModuleCat.extendScalars f) from
        ⟨inferInstance, inferInstance⟩)
  exact mappedCohomologyIso (ModuleCat.extendScalars f) K n
lemma finiteFreeDerivedGlobalSectionsIso_canonical_resolution_square
    (A : NativeModuleSheaves.ModuleSheaf R X) (n : ℕ) :
    (finiteFreeDerivedGlobalSectionsIso X f b A n).hom ≫
      (extendedInjectiveResolutionComputedIso X f b A n).hom ≫
      (extendedResolutionSectionsNatHomologyIso X f A n).hom =
    (ModuleCat.extendScalars f).map
      ((NativeModuleSheaves.nativeInjectiveResolution R X A).isoRightDerivedObj
        (NativeModuleSheaves.nativeGlobalSections R X) n).hom ≫
      (finiteFreeMappedCohomologyIso f b
        (((NativeModuleSheaves.nativeGlobalSections R X).mapHomologicalComplex (.up ℕ)).obj
          (NativeModuleSheaves.nativeInjectiveResolution R X A).cocomplex) n).inv ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (globalSectionsScalarComparisonNat X f) (.up ℕ)).app
          (NativeModuleSheaves.nativeInjectiveResolution R X A).cocomplex) n := by
  letI := moduleExtension_preservesSmallLimits f b
  letI : (ModuleCat.extendScalars f).PreservesHomology :=
    ((Functor.exact_tfae (ModuleCat.extendScalars f)).out 3 2).mp
      (show PreservesFiniteLimits (ModuleCat.extendScalars f) ∧
        PreservesFiniteColimits (ModuleCat.extendScalars f) from
        ⟨inferInstance, inferInstance⟩)
  simp [finiteFreeDerivedGlobalSectionsIso, extendedResolutionSectionsNatHomologyIso,
    finiteFreeMappedCohomologyIso,
    Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc]
  rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients




