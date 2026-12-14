import CodexAIGCNativeGodementSourceLinearComparison
import CodexAIGCComparisonFunctorTransport
import CodexAIGCComparisonAppendRealization

/-! Actual: genuine canonical hypercohomology/Godement Hn
naturality extends through every arrow of an arbitrary raw comparison chain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory Comparison NativeSheafCoefficients
variable (R : Type) [CommRing R] (X : TopCat)

def godementHypercohomologyNatIso (n : ℤ) :
    hypercohomologyComparisonFunctor X R n ≅
      nativeGodementSectionsBoundedFunctor R X ⋙
        BoundedCochain.cohomologyFunctor (ModuleCat R) n :=
  NatIso.ofComponents (fun C => nativeGodementHypercohomologyComputedIso R X C n)
    (fun g => nativeGodementHypercohomologyComputedIso_naturality R X g n)

lemma godementCohomologyFunctor_inverts (n : ℤ) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).IsInvertedBy
      (nativeGodementSectionsBoundedFunctor R X ⋙
        BoundedCochain.cohomologyFunctor (ModuleCat R) n) := by
  intro C D g hg
  exact BoundedCochain.quasiIso_inverted_cohomology (ModuleCat R) n
    ((nativeGodementSectionsBoundedFunctor R X).map g)
    (nativeGodementSectionsBoundedFunctor_quasiIso R X g hg)

lemma godementRawComparison_cohomology_square
    {C D : CochainComplex.Plus (ModuleSheaf R X)}
    (p : PseudoMorphism (CochainComplex.Plus.quasiIso (ModuleSheaf R X)) C D)
    (n : ℤ) :
    (godementHypercohomologyNatIso R X n).hom.app C ≫
      BoundedCochain.comparisonCohomologyMap (ModuleCat R)
        (p.map (nativeGodementSectionsBoundedFunctor R X)
          (nativeGodementSectionsBoundedFunctor_quasiIso R X)) n =
    p.realize (hypercohomologyComparisonFunctor X R n)
        (hypercohomologyComparisonFunctor_inverts X R n) ≫
      (godementHypercohomologyNatIso R X n).hom.app D := by
  have h := p.realize_naturality (godementHypercohomologyNatIso R X n).hom
    (hypercohomologyComparisonFunctor_inverts X R n)
    (godementCohomologyFunctor_inverts R X n)
  rw [← p.realize_map (nativeGodementSectionsBoundedFunctor R X)
    (nativeGodementSectionsBoundedFunctor_quasiIso R X)
    (BoundedCochain.cohomologyFunctor (ModuleCat R) n)
    (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat R) n)
    (godementCohomologyFunctor_inverts R X n)] at h
  exact h

end CodexAIGC.MixedHodge.NativeModuleSheaves