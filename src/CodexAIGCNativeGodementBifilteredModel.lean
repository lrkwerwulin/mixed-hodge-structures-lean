import CodexAIGCNativeGodementFilteredTotalBounds
import CodexAIGCExactFunctorGradedHodgeImage

/-! Prepared, unverified: the actual bounded bifiltered Godement total
model, including the real intersection-image Hodge filtration on its
weight grades. No total augmentation QI or graded filtration square is
assumed as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations NativeGodement
variable {R : Type} [CommRing R] {X : TopCat}

local instance : PreservesFiniteLimits (totalResolutionFunctor R X) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : (totalResolutionFunctor R X).PreservesMonomorphisms := by
  infer_instance

def BoundedBifiltered.godementTotalWithBound (C : BoundedBifiltered R X)
    (N : ℤ) [C.complex.IsStrictlyGE N] : BoundedBifiltered R X where
  complex := (totalResolutionFunctor R X).obj C.complex
  boundedBelow := ⟨N,totalResolution_isStrictlyGE R X C.complex N⟩
  weight := C.weight.mapTotal N
  hodge := C.hodge.mapTotal N

def BoundedBifiltered.godementTotal (C : BoundedBifiltered R X) :
    BoundedBifiltered R X := by
  classical
  let N := Classical.choose C.boundedBelow
  letI := Classical.choose_spec C.boundedBelow
  exact C.godementTotalWithBound N

def BoundedBifiltered.godementWeightGradeIso (C : BoundedBifiltered R X)
    (N a : ℤ) [C.complex.IsStrictlyGE N] :
    (C.godementTotalWithBound N).weight.graded a ≅
      (totalResolutionFunctor R X).obj (C.weight.graded a) :=
  C.weight.mapTotalGradedIso N a

theorem BoundedBifiltered.godementGradedHodgeStep (C : BoundedBifiltered R X)
    (N a p : ℤ) [C.complex.IsStrictlyGE N] :
    (Subobject.map (C.godementWeightGradeIso N a).hom).obj
      ((C.godementTotalWithBound N).gradedHodgeStep a p) =
      mappedSubobject (totalResolutionFunctor R X) (C.gradedHodgeStep a p) := by
  simpa only [BoundedBifiltered.godementWeightGradeIso,
    BoundedBifiltered.godementTotalWithBound,BoundedBifiltered.gradedHodgeStep,
    Increasing.mapTotalGradedIso,Increasing.mapTotal,Decreasing.mapTotal,
    Increasing.graded,Increasing.gradedInclusion,Increasing.gradedProjection,
    subquotientHodgeStep] using
    mappedSubquotientHodgeStep (totalResolutionFunctor R X)
      (C.weight.step (a-1)) (C.weight.step a) (C.hodge.step p)
      (C.weight.monotone (by omega))

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
