import CodexAIGCNativeGodementObjectComputation
import CodexAIGCNativeComplexFunctorExtendIso

/-! Prepared, unverified: the actual Nat-indexed sections of the Godement
resolution compute object derived global sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementSectionsComplex (A : ModuleSheaf R X) :
    CochainComplex (ModuleCat R) ℕ :=
  ((nativeGlobalSections R X).mapHomologicalComplex (.up ℕ)).obj
    ((NativeGodement.resolutionFunctor R X).obj A)

def nativeGodementSectionsComputedIso (A : ModuleSheaf R X) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).obj A ≅
      (nativeGodementSectionsComplex R X A).homology n :=
  nativeGodementObjectComputedIso R X A n ≪≫
    (homologyFunctor (ModuleCat R) (.up ℤ) (n : ℤ)).mapIso
      (nativeFunctorMapComplexExtendIso (nativeGlobalSections R X)
        ((NativeGodement.resolutionFunctor R X).obj A) ComplexShape.embeddingUpNat) ≪≫
    (nativeGodementSectionsComplex R X A).extendHomologyIso
      ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)

end CodexAIGC.MixedHodge.NativeModuleSheaves
