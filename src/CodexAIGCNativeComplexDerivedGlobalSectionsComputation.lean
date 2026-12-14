import CodexAIGCNativeBoundedBelowGlobalSectionsLocalization

/-! Actual derived global sections and hypercohomology are computed by the
constructed injective replacement complex, via native functor factorization isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeComplexDerivedGlobalSectionsComputedIso
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    (nativeComplexDerivedGlobalSections R X).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K) ≅
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
      (nativeComplexGlobalSectionsRepresentative R X K.obj (nativePlusLowerBound R X K)) :=
  (nativeComplexDerivedGlobalSectionsFactors R X).app K ≪≫
    ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).app
      (nativePlusInjectiveComplex R X K)

def nativeHypercohomologyComputedIso
    (K : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K) ≅
    (nativeComplexGlobalSectionsRepresentative R X K.obj
      (nativePlusLowerBound R X K)).homology n :=
  (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).mapIso
    (nativeComplexDerivedGlobalSectionsComputedIso R X K) ≪≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).app
      (nativeComplexGlobalSectionsRepresentative R X K.obj (nativePlusLowerBound R X K))

end CodexAIGC.MixedHodge.NativeModuleSheaves
