import CodexAIGCNativeSingleFilteredSheafRealization
import CodexAIGCNativeGodementSectionsStepComposition

/-! Actual: actual termwise F in the single-filtered
Godement model is the true image of the original F subcomplex under ΓTotG.
The equality is derived from composition of selected subobjects. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves
  ExactFunctorFiltrations ModuleSubcomplexFiltrations
variable {X : TopCat}
local instance : PreservesFiniteLimits (NativeGodement.totalResolutionFunctor ℂ X) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : (NativeGodement.totalResolutionFunctor ℂ X).PreservesMonomorphisms := by
  infer_instance
local instance : (moduleSectionsComplexFunctor (K := ℂ) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

lemma SingleFilteredSheafComplex.godementNative_hodge_step
    (C : SingleFilteredSheafComplex (X := X)) (i p : ℤ) :
    (C.godementNative.filtration i).step p =
      termRange (mappedSubobject (nativeGodementSectionsComplexFunctor ℂ X)
        (C.hodge.step p)) i := by
  let N := Classical.choose C.source.property
  letI := Classical.choose_spec C.source.property
  change termRange (mappedSubobject ((nativeGlobalSections ℂ X).mapHomologicalComplex (.up ℤ))
      (mappedSubobject (nativeGodementTotalComplexFunctor ℂ X) (C.hodge.step p))) i = _
  rw [mappedSubobject_comp]
  rfl

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
