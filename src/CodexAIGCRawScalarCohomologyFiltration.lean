import CodexAIGCCochainCohomologySubspaces
import CodexAIGCCochainDirectSumScalarHodgeFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory

theorem factorScalarCohomologyIso_induced_hodge
    (C : FilteredRationalCochainComplex.{0}) (n p : ℤ) :
    (CochainCohomologySubspaces.inducedSubspace C.complexifiedComplex n ((C.hodge n).step p)).map
      (factorScalarCohomologyIso C.complex n).hom.hom = (C.cohomologyHodge n).step p := by
  rw [factorScalarCohomologyIso_filtered]
  change ((C.toComplexBifiltered.cohomologyFiltration n).step p).map
    (ActualCohomScalarF.scalarCohomologyEquiv C n).toLinearMap = _
  exact ActualCohomScalarF.scalarCohomology_hodge_step C n p
end CodexAIGC.MixedHodge.CochainDirectSum