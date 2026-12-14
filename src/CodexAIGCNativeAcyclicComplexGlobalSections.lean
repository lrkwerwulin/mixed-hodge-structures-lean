import CodexAIGCNativeCycleGlobalSectionsAcyclic
import CodexAIGCLeftExactMappedCycles

/-! Prepared, unverified: Γ sends a bounded-below acyclic complex with
actual Γ-acyclic terms to an acyclic complex, by finite cycle induction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSections_map_acyclic
    (E : CochainComplex (ModuleSheaf R X) ℤ) (hE : E.Acyclic)
    (N : ℤ) [E.IsStrictlyGE N]
    (ht : ∀ i, NativeGlobalSectionsAcyclic R X (E.X i)) :
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj E).Acyclic := by
  intro i
  letI : Epi ((nativeGlobalSections R X).map (E.sc i).toCycles) := by
    have hidx : i-1+1 = i := by omega
    have h := nativeCycleGlobalSections_toCycles_epi R X E hE N ht (i-1)
    rw [hidx] at h
    exact h
  exact AcyclicResolution.mapped_shortComplex_exact_of_epi_toCycles
    (nativeGlobalSections R X) (E.sc i)

end CodexAIGC.MixedHodge.NativeModuleSheaves
