import CodexAIGCOneParameterLinearODE
import CodexAIGCFiniteOperatorDerivative

/-! Genuine operator-norm derivatives of one-parameter actions, derived
from pointwise derivatives and the one-parameter group law. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem oneParameter_operator_hasDerivAt (u : ℝ → V →L[ℝ] V)
    (hadd : ∀ s t, u (s + t) = u s * u t) (A : V →L[ℝ] V)
    (hzero : ∀ x : V, HasDerivAt (fun s : ℝ => u s x) (A x) 0)
    (t : ℝ) : HasDerivAt u (A * u t) t := by
  apply hasDerivAt_operator_of_pointwise
  intro x
  have h := oneParameter_action_hasDerivAt (fun s => (u s).toLinearMap)
    (fun s t => by
      apply LinearMap.ext
      intro y
      change u (s + t) y = u s (u t y)
      rw [hadd]
      rfl) A hzero t x
  exact h

end CodexAIGC.MixedHodge
