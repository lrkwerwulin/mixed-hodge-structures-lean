import CodexAIGCManifoldSmoothDifferentialForms
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! The genuine global differential forms are realized as algebraic
covectors by the actual exterior-power universal property. No metric,
frame, Hodge decomposition, or finite-dimensionality is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def fiberToAlternatingMap (n : ℕ) (x : M) : FormFiber I n x →ₗ[ℝ]
    ((TangentSpace I x) [⋀^Fin n]→ₗ[ℝ] ℝ) where
  toFun α := α.toAlternatingMap
  map_add' α β := by ext v; rfl
  map_smul' c α := by ext v; rfl

def fiberToExteriorDual (n : ℕ) (x : M) :
    FormFiber I n x →ₗ[ℝ] Module.Dual ℝ (⋀[ℝ]^n (TangentSpace I x)) :=
  (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (n := n)).toLinearMap.comp
    (fiberToAlternatingMap I n x)

@[simp] theorem fiberToExteriorDual_ιMulti (n : ℕ) (x : M)
    (α : FormFiber I n x) (v : Fin n → TangentSpace I x) :
    fiberToExteriorDual I n x α (exteriorPower.ιMulti ℝ n v) = α v := by
  change exteriorPower.alternatingMapLinearEquiv α.toAlternatingMap
    (exteriorPower.ιMulti ℝ n v) = α v
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

theorem fiberToExteriorDual_injective (n : ℕ) (x : M) :
    Function.Injective (fiberToExteriorDual I n x) := by
  intro α β h
  change exteriorPower.alternatingMapLinearEquiv α.toAlternatingMap =
    exteriorPower.alternatingMapLinearEquiv β.toAlternatingMap at h
  have he : α.toAlternatingMap = β.toAlternatingMap :=
    (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (n := n)).injective h
  ext v
  exact DFunLike.congr_fun he v

variable [IsManifold I ∞ M]

def exteriorCovectorRealization (n : ℕ) : SmoothForm (M := M) I n →ₗ[ℝ]
    (∀ x : M, Module.Dual ℝ (⋀[ℝ]^n (TangentSpace I x))) where
  toFun α x := fiberToExteriorDual I n x (α x)
  map_add' α β := by
    funext x
    exact (fiberToExteriorDual I n x).map_add (α x) (β x)
  map_smul' c α := by
    funext x
    exact (fiberToExteriorDual I n x).map_smul c (α x)

theorem exteriorCovectorRealization_injective (n : ℕ) :
    Function.Injective (exteriorCovectorRealization (M := M) I n) := by
  intro α β h
  apply smoothForm_ext I
  intro x
  apply fiberToExteriorDual_injective I n x
  exact congrArg (fun f => f x) h

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
