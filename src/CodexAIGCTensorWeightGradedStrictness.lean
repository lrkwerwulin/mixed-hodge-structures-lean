import CodexAIGCTensorGradedScalarTargetFiltration
import CodexAIGCTensorGradedSumCohomology
import CodexAIGCDirectSumStrictness
import CodexAIGCSpectralStrictTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open CategoryTheory HomologicalComplex Complexification
variable (H J : NormalizedRationalMixedHodgeComplex.{0}) (N M : ℤ)
  [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance gradedStrictTensorH_GE (a : ℤ) : (H.filtered.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := H.filtered.weightGraded_isStrictlyGE a N inferInstance
local instance gradedStrictTensorJ_GE (a : ℤ) : (J.filtered.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := J.filtered.weightGraded_isStrictlyGE a M inferInstance

theorem tensorGradedSum_differentialStrict (m i p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict
      ((CochainDirectSum.complex (fun a => CochainDirectSum.scalarComplex (H.tensorGradedFamily J m a))).d i (i+1)).hom
      (H.filtered.tensorGradedComplexSumHodgeStep J.filtered N M m i p)
      (H.filtered.tensorGradedComplexSumHodgeStep J.filtered N M m (i+1) p) := by
  apply directSum_lmap_strict
  intro a
  letI : (H.weightGradedHodgeComplex a).filtered.complex.IsStrictlyGE N :=
    H.filtered.weightGraded_isStrictlyGE a N inferInstance
  letI : (J.weightGradedHodgeComplex (m-a)).filtered.complex.IsStrictlyGE M :=
    J.filtered.weightGraded_isStrictlyGE (m-a) M inferInstance
  exact ((H.weightGradedHodgeComplex a).tensor (J.weightGradedHodgeComplex (m-a)) N M).isHodgeComplex.strict_differential i p

theorem tensorWeightGraded_differentialStrict (m i p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict
      (((H.filtered.tensor J.filtered N M).gradedDifferential m i (i+1)).baseChange ℂ)
      (((H.filtered.tensor J.filtered N M).gradedHodge m i).step p)
      (((H.filtered.tensor J.filtered N M).gradedHodge m (i+1)).step p) := by
  let e := H.filtered.tensorGradedScalarTargetIso J.filtered N M m
  let ei := (Hom.isoApp e i).toLinearEquiv
  let ej := (Hom.isoApp e (i+1)).toLinearEquiv
  have hi := H.filtered.tensorGradedScalarTargetIso_hodge J.filtered N M m i p
  have hj := H.filtered.tensorGradedScalarTargetIso_hodge J.filtered N M m (i+1) p
  have hip := (Submodule.map_symm_eq_iff ei).mpr hi
  have hjp := (Submodule.map_symm_eq_iff ej).mpr hj
  apply strict_transport ei.symm ej.symm _ _ _ _ _ _ _ hip hjp
    (H.tensorGradedSum_differentialStrict J N M m i p)
  exact congrArg (fun f => f.hom) (e.inv.comm i (i+1)).symm
end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
