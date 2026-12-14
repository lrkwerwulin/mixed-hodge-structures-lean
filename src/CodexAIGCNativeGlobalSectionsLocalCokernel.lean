import CodexAIGCNativeObjectAcyclicDimensionShift
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! Prepared, unverified. Γ preserves an actual short exact sequence when
its kernel object has vanishing positive derived Γ. No global exactness
of Γ and no assumed graded comparison are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSections_shortExact_of_acyclic_kernel
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact)
    (h₁ : NativeGlobalSectionsAcyclic R X S.X₁) :
    (S.map (nativeGlobalSections R X)).ShortExact := by
  letI : Mono S.f := hS.mono_f
  letI : Epi ((nativeGlobalSections R X).map S.g) :=
    nativeGlobalSections_map_epi_of_acyclic_kernel R X S hS h₁
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel (nativeGlobalSections R X)
      inferInstance inferInstance)
    (by change Mono ((nativeGlobalSections R X).map S.f); infer_instance)
    (by change Epi ((nativeGlobalSections R X).map S.g); infer_instance)

def nativeGlobalSectionsCokernelIso
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact)
    (h₁ : NativeGlobalSectionsAcyclic R X S.X₁) :
    cokernel ((nativeGlobalSections R X).map S.f) ≅
      (nativeGlobalSections R X).obj S.X₃ :=
  (cokernelIsCokernel ((nativeGlobalSections R X).map S.f)).coconePointUniqueUpToIso
    (nativeGlobalSections_shortExact_of_acyclic_kernel R X S hS h₁).gIsCokernel

end CodexAIGC.MixedHodge.NativeModuleSheaves