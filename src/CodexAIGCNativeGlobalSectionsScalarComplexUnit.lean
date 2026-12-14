import CodexAIGCNativeGlobalSectionsScalarUnitDictionary

/-! Actual: the global-sections mate on a whole complex
has as its genuine componentwise adjoint the actual sheaf unit and the
canonical restriction-of-sections dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma globalSectionsScalarComparison_complex_unit
    (C : CochainComplex (ModuleSheaf R X) ℤ) (i : ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _)
        (((NatTrans.mapHomologicalComplex (globalSectionsScalarComparisonNat X f)
          (.up ℤ)).app C).f i) =
      ((((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (complexUnit X f C)).f i) ≫
        (((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
          (.up ℤ)).app ((extendComplex X f).obj C)).hom.f i) := by
  exact globalSectionsScalarComparisonNat_adjoint_unit X f (C.X i)

end CodexAIGC.MixedHodge.NativeSheafCoefficients

