import CodexAIGCActualCohomScalarCanonical
import CodexAIGCActualCohomScalarShortComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.ActualCohomScalarF
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})
def computedScalarCohomologyEquiv (n : ℤ) : C.complexifiedComplex.homology n ≃ₗ[ℂ]
    Carrier (C.complex.homology n) :=
  ((C.complexifiedComplex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)) ≪≫
    (C.complex.sc' (n-1) n (n+1)).mapHomologyIso scalarFunctor ≪≫
      scalarFunctor.mapIso (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).symm).toLinearEquiv

theorem shortCyclesEquiv_eq (n : ℤ) :
    shortCyclesEquiv (C.complex.sc' (n-1) n (n+1)) = (C.cyclesComplexEquiv n).symm := by
  apply LinearEquiv.ext
  intro x
  apply tensorSubspaceEmbedding_injective (C.cochainCycles n)
  have he := congrArg (fun f => f.hom x)
    (shortCyclesEquiv_embedding (C.complex.sc' (n-1) n (n+1)))
  change (C.cochainCycles n).subtype.baseChange ℂ
    (shortCyclesEquiv (C.complex.sc' (n-1) n (n+1)) x) = x.val at he
  rw [he]
  have he' := C.cyclesComplexEquiv_coe n ((C.cyclesComplexEquiv n).symm x)
  rw [LinearEquiv.apply_symm_apply] at he'
  exact he'
end CodexAIGC.MixedHodge.ActualCohomScalarF