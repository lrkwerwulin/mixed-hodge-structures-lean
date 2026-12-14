import CodexAIGCFiniteDimensionalWeakDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Genuine finite-dimensional smoothness from separating linear
functionals. This is the smooth analogue of the verified weak derivative
bridge, and supplies an actual ambient-matrix route for SL2 actions. -/
noncomputable section
open scoped ContDiff
namespace CodexAIGC.MixedHodge
variable {E V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem contDiff_of_separating_functionals (φ : ι → Module.Dual ℝ V)
    (hsep : ∀ x : V, (∀ i, φ i x = 0) → x = 0)
    (n : ℕ∞ω) (f : E → V) (hφ : ∀ i, ContDiff ℝ n (fun x => φ i (f x))) :
    ContDiff ℝ n f := by
  classical
  have hall (ψ : Module.Dual ℝ V) : ContDiff ℝ n (fun x => ψ (f x)) := by
    have hm : ψ ∈ Submodule.span ℝ (Set.range φ) := by
      rw [separating_functionals_span φ hsep]
      trivial
    refine Submodule.span_induction (p := fun ψ _ =>
      ContDiff ℝ n (fun x => ψ (f x))) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      exact hφ i
    · simpa using (contDiff_const : ContDiff ℝ n (fun _ : E => (0 : ℝ)))
    · intro ψ χ _ _ hψ hχ
      convert hψ.add hχ using 1
      ext x
      simp only [LinearMap.add_apply]
    · intro c ψ _ hψ
      convert hψ.const_smul c using 1
      ext x
      simp only [LinearMap.smul_apply]
  let b := Module.finBasis ℝ V
  have hs := ContDiff.sum (s := Finset.univ)
    (fun i _ => (hall (b.coord i)).smul_const (b i))
  simpa only [Module.Basis.coord_apply, b.sum_repr] using hs

end CodexAIGC.MixedHodge
