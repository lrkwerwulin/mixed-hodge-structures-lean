import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso

/-! Prepared, unverified: genuine B.18 for an augmented Γ-acyclic sheaf
resolution. The resolved object need not itself be Γ-acyclic. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeAcyclicSheafResolutionComputedIso
    (S : ModuleSheaf R X) (K : CochainComplex.Plus (ModuleSheaf R X))
    (a : nativeSheafObjectAsBoundedComplex R X S ⟶ K) [QuasiIso a.hom]
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i)) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).obj S ≅
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj K.obj).homology (n : ℤ) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R X)
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a
    (show QuasiIso a.hom from inferInstance)
  exact (nativeObjectComplexDerivedGlobalSectionsIso R X S n).symm ≪≫
    (nativeHypercohomologyFunctor R X (n : ℤ)).mapIso (asIso (W.Q.map a)) ≪≫
    nativeAcyclicHypercohomologyComputedIso R X K hK (n : ℤ)

end CodexAIGC.MixedHodge.NativeModuleSheaves
