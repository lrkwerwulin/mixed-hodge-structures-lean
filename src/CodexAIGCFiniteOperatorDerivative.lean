import CodexAIGCFiniteDimensionalWeakDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Pointwise derivatives of a finite-dimensional operator curve give its
actual derivative in the continuous-operator norm. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

def operatorEvaluation (x : V) (φ : Module.Dual ℝ V) :
    Module.Dual ℝ (V →L[ℝ] V) where
  toFun T := φ (T x)
  map_add' T U := by simp
  map_smul' c T := by simp

omit [FiniteDimensional ℝ V] in
theorem operatorEvaluations_separating (T : V →L[ℝ] V)
    (h : ∀ i : V × Module.Dual ℝ V, operatorEvaluation i.1 i.2 T = 0) : T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  exact (Module.forall_dual_apply_eq_zero_iff ℝ (T x)).mp (fun φ => h (x, φ))

theorem hasDerivAt_operator_of_pointwise (f : ℝ → V →L[ℝ] V)
    (d : V →L[ℝ] V) (t : ℝ)
    (hf : ∀ x : V, HasDerivAt (fun s : ℝ => f s x) (d x) t) :
    HasDerivAt f d t := by
  apply hasDerivAt_of_separating_functionals
    (fun i : V × Module.Dual ℝ V => operatorEvaluation i.1 i.2)
    operatorEvaluations_separating
  rintro ⟨x, φ⟩
  let φc : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ
  have h := φc.hasFDerivAt.comp_hasDerivAt t (hf x)
  change CanonicalRealDerivativeAt (fun s : ℝ => φ (f s x)) (φ (d x)) t
  exact h

end CodexAIGC.MixedHodge

