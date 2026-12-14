import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Module.LinearMap.End

/-! Derivatives of an actual curve of linear maps are determined by any
actual spanning set. This uses linearity and scalar derivative rules, without
assuming differentiability on vectors outside the given spanning set. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem linearCurve_hasDerivAt_of_span (F : ℝ → Module.End ℝ V)
    (A : Module.End ℝ V) (s : Set V) (hspan : Submodule.span ℝ s = ⊤)
    (t : ℝ) (hs : ∀ v ∈ s, HasDerivAt (fun u : ℝ => F u v) (A v) t)
    (v : V) : HasDerivAt (fun u : ℝ => F u v) (A v) t := by
  have hv : v ∈ Submodule.span ℝ s := by
    rw [hspan]
    trivial
  refine Submodule.span_induction (p := fun x _ =>
    HasDerivAt (fun u : ℝ => F u x) (A x) t) hs ?_ ?_ ?_ hv
  · simpa only [map_zero] using hasDerivAt_const t (0 : V)
  · intro x y _ _ hx hy
    convert hx.add hy using 1
    · ext u
      simp only [map_add, Pi.add_apply]
    · simp only [map_add]
  · intro c x _ hx
    convert HasDerivAt.const_smul c hx using 1
    · ext u
      simp only [map_smul, Pi.smul_apply]
    · simp only [map_smul]

end CodexAIGC.MixedHodge
