import CodexAIGCNativeSheafComplexInjectiveReplacement
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-! Actual global sections preserve quasi-isomorphisms between K-injective
sheaf complexes because additive functors preserve genuine homotopy equivalences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSections_map_quasiIso_of_isKInjective
    {K L : CochainComplex (ModuleSheaf R X) ℤ}
    [K.IsKInjective] [L.IsKInjective] (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map f) := by
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp inferInstance
  apply homotopyEquivalences_le_quasiIso (ModuleCat.{u} R) (.up ℤ) _
  refine ⟨(nativeGlobalSections R X).mapHomotopyEquiv e, ?_⟩
  change ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map e.hom = _
  rw [he]

def nativeGlobalSectionsHomologyIsoOfKInjectiveQuasiIso
    {K L : CochainComplex (ModuleSheaf R X) ℤ}
    [K.IsKInjective] [L.IsKInjective] (f : K ⟶ L) [QuasiIso f] (n : ℤ) :
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj K).homology n ≅
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj L).homology n := by
  letI := nativeGlobalSections_map_quasiIso_of_isKInjective R X f
  exact isoOfQuasiIsoAt
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map f) n

end CodexAIGC.MixedHodge.NativeModuleSheaves
