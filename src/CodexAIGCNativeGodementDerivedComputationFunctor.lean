import CodexAIGCNativeGodementSectionsNaturality

/-! Prepared, unverified: the actual Godement computation of object
right-derived Γ is a natural isomorphism of genuine functors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementSectionsFunctor :
    ModuleSheaf R X ⥤ CochainComplex (ModuleCat R) ℕ :=
  NativeGodement.resolutionFunctor R X ⋙
    (nativeGlobalSections R X).mapHomologicalComplex (.up ℕ)

def nativeGodementDerivedComputationNatIso (n : ℕ) :
    nativeDerivedGlobalSections R X n ≅
      nativeGodementSectionsFunctor R X ⋙ homologyFunctor (ModuleCat R) (.up ℕ) n :=
  NatIso.ofComponents (fun A => nativeGodementSectionsComputedIso R X A n)
    (fun f => nativeGodementSectionsComputedIso_naturality R X f n)

end CodexAIGC.MixedHodge.NativeModuleSheaves
