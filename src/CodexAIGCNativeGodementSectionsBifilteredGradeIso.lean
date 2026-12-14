import CodexAIGCModuleSubcomplexSelectedHodgeTransport
import CodexAIGCNativeGodementBifilteredSectionsGradedComparison

/-! Prepared, unverified: the genuine bifiltered module factory grade,
with its selected categorical induced Hodge images. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}
local instance : (moduleSectionsComplexFunctor (K := K) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

def BoundedBifiltered.weightFrontend (C : BoundedBifiltered K X) : BoundedFiltered K X :=
  ⟨C.complex, C.boundedBelow, C.weight⟩

def BoundedBifiltered.godementSectionsCategoricalGradedIso
    (C : BoundedBifiltered K X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    cokernel (Subobject.ofLE
      ((C.godementTotalWithBound N).weight.moduleSectionsSteps (a-1))
      ((C.godementTotalWithBound N).weight.moduleSectionsSteps a)
      ((mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))).comp
        (C.godementTotalWithBound N).weight.monotone (by omega))) ≅
      (nativeGodementSectionsComplexFunctor K X).obj (C.weight.graded a) :=
  subobjectQuotientIsoOfEq _ _ _ _
    (C.godementSectionsWeightStep_eq N (a-1)) (C.godementSectionsWeightStep_eq N a)
    _ _ ≪≫ C.weight.nativeGodementSectionsGradedIso a N

def BoundedBifiltered.godementSectionsWeightGradedIso
    (C : BoundedBifiltered K X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    (C.godementSectionsBifilteredWithBound N).weightGraded a ≅
      (nativeGodementSectionsComplexFunctor K X).obj (C.weight.graded a) := by
  let D := C.godementTotalWithBound N
  let W := D.weight.moduleSectionsSteps
  let hW : Monotone W :=
    (mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))).comp
      D.weight.monotone
  exact (categoricalRangeWeightGradedIso W hW D.weight.moduleSectionsSteps_bounded a).symm ≪≫
    C.godementSectionsCategoricalGradedIso N a
lemma BoundedBifiltered.godementSectionsCategoricalGradedIso_hodge
    (C : BoundedBifiltered K X) (N a p : ℤ) [C.complex.IsStrictlyGE N] :
    (Subobject.map (C.godementSectionsCategoricalGradedIso N a).hom).obj
      (subquotientHodgeStep
        ((C.godementTotalWithBound N).weight.moduleSectionsSteps (a-1))
        ((C.godementTotalWithBound N).weight.moduleSectionsSteps a)
        ((C.godementTotalWithBound N).hodge.moduleSectionsSteps p) _) =
    mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.gradedHodgeStep a p) := by
  dsimp only [godementSectionsCategoricalGradedIso, Iso.trans_hom]
  rw [Subobject.map_comp]
  rw [subobjectQuotientIsoOfEq_hodgeImage _ _ _ _ _ _
    (C.godementSectionsWeightStep_eq N (a-1)) (C.godementSectionsWeightStep_eq N a)
    (C.godementSectionsHodgeStep_eq N p)]
  exact C.nativeGodementGradedHodgeStep_transport a p N

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData