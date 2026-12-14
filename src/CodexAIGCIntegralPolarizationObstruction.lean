import Mathlib.Algebra.Module.LinearMap.Basic
import Lean.Elab.Tactic.Omega

/-! Explicit integral obstructions to interpreting 2.11/2.12 without coefficient qualifications. -/
namespace CodexAIGC.MixedHodge.IntegralPolarizationObstruction

def twoMap : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

@[simp] theorem twoMap_apply (z : ℤ) : twoMap z = 2*z := rfl

theorem twoMap_injective : Function.Injective twoMap := by
  intro x y h
  change 2*x=2*y at h
  omega

theorem twoMap_not_surjective : ¬ Function.Surjective twoMap := by
  intro h
  obtain ⟨z, hz⟩ := h 1
  change 2*z=1 at hz
  omega

/-- The injection by two has no integral linear retraction. -/
theorem twoMap_no_retraction (r : ℤ →ₗ[ℤ] ℤ) : r.comp twoMap ≠ LinearMap.id := by
  intro h
  have he := congrArg (fun t => t (1 : ℤ)) h
  change r (2*1) = 1 at he
  have hl := r.map_smul (2 : ℤ) (1 : ℤ)
  change r (2*1) = 2*r 1 at hl
  omega

end CodexAIGC.MixedHodge.IntegralPolarizationObstruction
