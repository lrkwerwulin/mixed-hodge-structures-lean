import CodexAIGCRadialIntegrandDifferentials

/-! The genuine pointwise radial integrand identity,
derived from native derivatives and finite alternation, before integration. -/
noncomputable section
namespace CodexAIGC.MixedHodge.RadialForms
open ContinuousAlternatingMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Spatial exterior differentiation plus insertion into dη equals the
actual time-derivative expression of t^(n+1)η(tx). -/
lemma radial_integrand_homotopy_identity
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (t : ℝ) (x : E)
    (hη : DifferentiableAt ℝ η (t • x)) :
    extDeriv (fun y => t ^ n • (η (t • y)).curryLeft y) x +
      t ^ (n + 1) • (extDeriv η (t • x)).curryLeft x =
      (((n + 1 : ℕ) : ℝ) * t ^ n) • η (t • x) +
        t ^ (n + 1) • (fderiv ℝ η (t • x)) x := by
  have hr := radialIntegrand_hasFDerivAt η t x (fderiv ℝ η (t • x)) hη.hasFDerivAt
  rw [extDeriv, hr.fderiv, alternatizeUncurryFin_smul,
    alternatizeUncurryFin_add, alternatizeUncurryFin_smul,
    alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, extDeriv]
  simp only [smul_smul, ← pow_succ]
  rw [add_assoc, ← smul_add, alternatize_insertion_add_insertion_alternatize]
  simp only [mul_comm]

end CodexAIGC.MixedHodge.RadialForms



