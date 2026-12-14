import CodexAIGCWeightGradedScalarComplex
import CodexAIGCSpectralStrictTransport

/-! Actual GrW differential strictness transports along the canonical scalar
cochain isomorphism. This is an equivalence of the two concrete presentations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})

theorem weightGradedScalar_differential_strict (m i p : ℤ)
    (h : CodexAIGC.FilteredLinearMap.Strict
      ((C.gradedDifferential m i (i+1)).baseChange ℂ)
      ((C.gradedHodge m i).step p) ((C.gradedHodge m (i+1)).step p)) :
    CodexAIGC.FilteredLinearMap.Strict
      (((C.toComplexBifiltered.weightGradedFiltered m).complex.d i (i+1)).hom)
      (((C.toComplexBifiltered.weightGradedFiltered m).filtration i).step p)
      (((C.toComplexBifiltered.weightGradedFiltered m).filtration (i+1)).step p) := by
  apply strict_transport (C.weightGradedScalarTermEquiv m i)
    (C.weightGradedScalarTermEquiv m (i+1)) _ _
  · exact (congrArg ModuleCat.Hom.hom
      ((C.weightGradedScalarComplexIso m).hom.comm i (i+1))).symm
  · exact C.weightGradedScalarTermEquiv_hodge m i p
  · exact C.weightGradedScalarTermEquiv_hodge m (i+1) p
  · exact h

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
