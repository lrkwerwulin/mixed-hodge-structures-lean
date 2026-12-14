import CodexAIGCFiniteDimensionalWeakSmoothness
import CodexAIGCFiniteOperatorDerivative

/-! Smoothness of actual finite-dimensional linear-operator families.
The spanning and operator bridges do not assume smoothness as a field. -/
noncomputable section
open scoped ContDiff
namespace CodexAIGC.MixedHodge
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem linearOperator_contDiff_of_span (F : E → Module.End ℝ V)
    (n : ℕ∞ω) (s : Set V) (hspan : Submodule.span ℝ s = ⊤)
    (hs : ∀ v ∈ s, ContDiff ℝ n (fun u => F u v)) (v : V) :
    ContDiff ℝ n (fun u => F u v) := by
  have hv : v ∈ Submodule.span ℝ s := by rw [hspan]; trivial
  refine Submodule.span_induction (p := fun x _ =>
    ContDiff ℝ n (fun u => F u x)) hs ?_ ?_ ?_ hv
  · simpa only [map_zero] using (contDiff_const : ContDiff ℝ n (fun _ : E => (0 : V)))
  · intro x y _ _ hx hy
    convert hx.add hy using 1
    ext u
    simp only [map_add]
  · intro c x _ hx
    convert hx.const_smul c using 1
    ext u
    simp only [map_smul]

variable [FiniteDimensional ℝ V]

theorem contDiff_operator_of_pointwise (F : E → V →L[ℝ] V)
    (n : ℕ∞ω) (hF : ∀ v : V, ContDiff ℝ n (fun u => F u v)) : ContDiff ℝ n F := by
  apply contDiff_of_separating_functionals
    (fun i : V × Module.Dual ℝ V => operatorEvaluation i.1 i.2)
    operatorEvaluations_separating
  rintro ⟨v, φ⟩
  let φc : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ
  exact φc.contDiff.comp (hF v)

end CodexAIGC.MixedHodge
