import CodexAIGCFiltrationSpectralGradedComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

/-- Actual Hn(GrF_p K) and GrF_p Hn(K), with no finite-dimensional term requirement. -/
def gradedFiltrationCohomologyEquiv (hstrict : ∀ r, C.PageDifferentialStrict r) (p n : ℤ) :
    (C.gradedFiltrationComplex p).complex.homology n ≃ₗ[K]
      GradedQuotient ((C.cohomologyFiltration n).step p) ((C.cohomologyFiltration n).step (p+1)) :=
  (((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℤ) n).mapIso
    (C.filtrationSpectralGradedComplexIso p)).toLinearEquiv.symm).trans
    ((C.filtrationSpectralComplex.eOneComplexHomologyIso (-p) n).toLinearEquiv.symm.trans
      (C.filtrationEOneCohomologyEquiv hstrict p n))

end CodexAIGC.MixedHodge.BifilteredCochainComplex
