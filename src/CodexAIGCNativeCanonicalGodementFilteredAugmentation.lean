import CodexAIGCNativeGodementBifilteredModel
import CodexAIGCExactFunctorAugmentedSubobjects
import CodexAIGCNativeCanonicalGodementAugmentationQuasiIso
import CodexAIGCNativeSheafWeightedGradedFunctor

/-! Actual: the actual canonical Godement augmentation is an
actual weighted map and a filtered quasi-isomorphism.  Grade-wise QI is
derived from the true cokernel comparison and canonical augmentation QI. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations NativeGodement NativeModuleSheaves
variable {R : Type} [CommRing R] {X : TopCat}

local instance : PreservesFiniteLimits (totalResolutionFunctor R X) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : (totalResolutionFunctor R X).PreservesMonomorphisms := by
  infer_instance

def BoundedFiltered.godementTotalWithBound (C : BoundedFiltered R X)
    (N : ℤ) [C.complex.IsStrictlyGE N] : BoundedFiltered R X where
  complex := (totalResolutionFunctor R X).obj C.complex
  boundedBelow := ⟨N,totalResolution_isStrictlyGE R X C.complex N⟩
  weight := C.weight.mapTotal N

def BoundedFiltered.godementTotal (C : BoundedFiltered R X) : BoundedFiltered R X := by
  classical
  let N := Classical.choose C.boundedBelow
  letI := Classical.choose_spec C.boundedBelow
  exact C.godementTotalWithBound N

def BoundedFiltered.canonicalGodementWeightedAugmentation
    (C : BoundedFiltered R X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    WeightedMap C (C.godementTotalWithBound N) where
  chainMap := (nativeGodementTotalAugmentation R X).app C.complex
  weightMap a := augmentationSubobjectArrow (totalResolutionFunctor R X)
    (nativeGodementTotalAugmentation R X) (C.weight.step a)
  comm a := augmentationSubobjectArrow_arrow (totalResolutionFunctor R X)
    (nativeGodementTotalAugmentation R X) (C.weight.step a)

lemma BoundedFiltered.canonicalGodementWeightedAugmentation_graded_comparison
    (C : BoundedFiltered R X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    (C.canonicalGodementWeightedAugmentation N).gradedMap a ≫
      (C.weight.mapTotalGradedIso N a).hom =
    (nativeGodementTotalAugmentation R X).app (C.weight.graded a) := by
  simpa only [canonicalGodementWeightedAugmentation,WeightedMap.gradedMap,
    BoundedFiltered.godementTotalWithBound,Increasing.mapTotal,
    Increasing.mapTotalGradedIso,Increasing.gradedInclusion,Increasing.graded,
    augmentationSubquotientArrow] using
      augmentationSubquotientArrow_comparison (totalResolutionFunctor R X)
        (nativeGodementTotalAugmentation R X) (C.weight.step (a-1))
        (C.weight.step a) (C.weight.monotone (by omega))

instance BoundedFiltered.canonicalGodementWeightedAugmentation_graded_quasiIso
    (C : BoundedFiltered R X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    QuasiIso ((C.canonicalGodementWeightedAugmentation N).gradedMap a) := by
  have h : QuasiIso ((C.canonicalGodementWeightedAugmentation N).gradedMap a ≫
      (C.weight.mapTotalGradedIso N a).hom) := by
    rw [C.canonicalGodementWeightedAugmentation_graded_comparison]
    infer_instance
  exact (quasiIso_iff_comp_right _ (C.weight.mapTotalGradedIso N a).hom).mp h

theorem BoundedFiltered.canonicalGodementWeightedAugmentation_filteredQuasiIso
    (C : BoundedFiltered R X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    FilteredQuasiIso R X (C.canonicalGodementWeightedAugmentation N) := by
  intro a
  exact C.canonicalGodementWeightedAugmentation_graded_quasiIso N a

instance BoundedFiltered.canonicalGodementWeightedAugmentation_chain_quasiIso
    (C : BoundedFiltered R X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    QuasiIso (C.canonicalGodementWeightedAugmentation N).chainMap := by
  change QuasiIso ((nativeGodementTotalAugmentation R X).app C.complex)
  infer_instance

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData


