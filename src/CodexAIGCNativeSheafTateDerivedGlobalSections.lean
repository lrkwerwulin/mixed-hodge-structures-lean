import CodexAIGCNativeSheafTateLocalization
import CodexAIGCNativeComplexDerivedGlobalSectionsComputation

/-! Prepared and unverified: rank-one Tate compatibility with the actual
constructed bounded-below RΓ and native hypercohomology. This uses the
literal tensor basis on each side, with no general scalar-commutation input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafIntegerTate
open CategoryTheory
variable (R : Type) [CommRing R] (X : TopCat) (k : ℤ)

def derivedTateComputedIso (C : CochainComplex.Plus (SheafCategory R X)) :
    (NativeModuleSheaves.nativeComplexDerivedGlobalSections R X).obj
      ((boundedQuasiIso R X).Q.obj ((boundedComplexFunctor R X k).obj C)) ≅
    (HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).obj
      (IntegerTateTensor.complex R k
        (NativeModuleSheaves.nativeComplexGlobalSectionsRepresentative R X C.obj
          (NativeModuleSheaves.nativePlusLowerBound R X C))) :=
  (NativeModuleSheaves.nativeComplexDerivedGlobalSections R X).mapIso
      ((boundedQuasiIso R X).Q.mapIso (boundedBasisIso R X k C)) ≪≫
    NativeModuleSheaves.nativeComplexDerivedGlobalSectionsComputedIso R X C ≪≫
    (HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).mapIso
      (IntegerTateTensor.basisChainIso R k
        (NativeModuleSheaves.nativeComplexGlobalSectionsRepresentative R X C.obj
          (NativeModuleSheaves.nativePlusLowerBound R X C))).symm

def derivedTateHypercohomologyIso (C : CochainComplex.Plus (SheafCategory R X)) (n : ℤ) :
    (NativeModuleSheaves.nativeHypercohomologyFunctor R X n).obj
      ((boundedQuasiIso R X).Q.obj ((boundedComplexFunctor R X k).obj C)) ≅
    (IntegerTateTensor.moduleFunctor R k).obj
      ((NativeModuleSheaves.nativeHypercohomologyFunctor R X n).obj
        ((boundedQuasiIso R X).Q.obj C)) :=
  (NativeModuleSheaves.nativeHypercohomologyFunctor R X n).mapIso
      ((boundedQuasiIso R X).Q.mapIso (boundedBasisIso R X k C)) ≪≫
    ((IntegerTateTensor.basisNatIso R k).app
      ((NativeModuleSheaves.nativeHypercohomologyFunctor R X n).obj
        ((boundedQuasiIso R X).Q.obj C))).symm

end CodexAIGC.MixedHodge.NativeSheafIntegerTate