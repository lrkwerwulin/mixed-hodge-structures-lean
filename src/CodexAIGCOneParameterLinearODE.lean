import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A genuine one-parameter linear action is determined by its derivative
at zero. The global differential equation is derived from its group law. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem oneParameter_action_hasDerivAt (u : ℝ → Module.End ℝ V)
    (hadd : ∀ s t, u (s + t) = u s * u t) (A : V →L[ℝ] V)
    (hzero : ∀ x : V, HasDerivAt (fun s : ℝ => u s x) (A x) 0)
    (t : ℝ) (x : V) : HasDerivAt (fun s : ℝ => u s x) (A (u t x)) t := by
  have hg : HasDerivAt (fun s : ℝ => u (s + t) x) (A (u t x)) 0 := by
    convert hzero (u t x) using 1
    funext s
    rw [hadd, Module.End.mul_apply]
  have ht : HasDerivAt (fun s : ℝ => u (s + t) x) (A (u t x)) (t - t) := by
    simpa only [sub_self] using hg
  simpa only [sub_add_cancel] using ht.comp_sub_const t t

theorem oneParameter_action_unique (u v : ℝ → Module.End ℝ V)
    (huadd : ∀ s t, u (s + t) = u s * u t)
    (hvadd : ∀ s t, v (s + t) = v s * v t)
    (huone : u 0 = 1) (hvone : v 0 = 1) (A : V →L[ℝ] V)
    (hu : ∀ x : V, HasDerivAt (fun s : ℝ => u s x) (A x) 0)
    (hv : ∀ x : V, HasDerivAt (fun s : ℝ => v s x) (A x) 0) : u = v := by
  funext t
  apply LinearMap.ext
  intro x
  have he : (fun s : ℝ => u s x) = (fun s : ℝ => v s x) :=
    ODE_solution_unique_univ (v := fun _ y => A y) (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => A.lipschitz.lipschitzOnWith)
      (fun s => ⟨oneParameter_action_hasDerivAt u huadd A hu s x, Set.mem_univ _⟩)
      (fun s => ⟨oneParameter_action_hasDerivAt v hvadd A hv s x, Set.mem_univ _⟩)
      (by simp only [huone, hvone])
  exact congrFun he t

theorem oneParameter_action_unique_finite [FiniteDimensional ℝ V]
    (u v : ℝ → Module.End ℝ V)
    (huadd : ∀ s t, u (s + t) = u s * u t)
    (hvadd : ∀ s t, v (s + t) = v s * v t)
    (huone : u 0 = 1) (hvone : v 0 = 1) (A : Module.End ℝ V)
    (hu : ∀ x : V, HasDerivAt (fun s : ℝ => u s x) (A x) 0)
    (hv : ∀ x : V, HasDerivAt (fun s : ℝ => v s x) (A x) 0) : u = v :=
  oneParameter_action_unique u v huadd hvadd huone hvone
    (LinearMap.toContinuousLinearMap A) hu hv

end CodexAIGC.MixedHodge
