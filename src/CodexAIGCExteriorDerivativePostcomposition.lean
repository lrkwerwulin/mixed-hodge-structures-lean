import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Fixed real-linear coefficient maps commute with the actual exterior
derivative. Only genuine local differentiability and unique derivatives
are used. -/
noncomputable section
open Set
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem extDerivWithin_postcompose {n : ℕ} (L : F →L[ℝ] G)
    (ω : E → E [⋀^Fin n]→L[ℝ] F) (U : Set E) (x : E)
    (hU : UniqueDiffWithinAt ℝ U x) (hω : DifferentiableWithinAt ℝ ω U x) :
    extDerivWithin (fun y => L.compContinuousAlternatingMap (ω y)) U x =
      L.compContinuousAlternatingMap (extDerivWithin ω U x) := by
  let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) L
  have hd : fderivWithin ℝ (fun y => L.compContinuousAlternatingMap (ω y)) U x =
      A.comp (fderivWithin ℝ ω U x) :=
    (A.hasFDerivAt.comp_hasFDerivWithinAt x hω.hasFDerivWithinAt).fderivWithin hU
  rw [extDerivWithin,hd]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply,extDerivWithin,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,A,
    ContinuousLinearMap.comp_apply,map_sum]

end CodexAIGC.MixedHodge.LocalDifferentialForms
