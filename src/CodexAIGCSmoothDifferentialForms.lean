import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual smooth differential forms and exterior differentiation on a real
normed space. This is a local de Rham foundation; it does not assert a
manifold Hodge theorem, a Kähler identity, or finite-dimensional cohomology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.SmoothDifferentialForms
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def smoothFormSubmodule (n : ℕ) :
    Submodule ℝ (E → E [⋀^Fin n]→L[ℝ] ℝ) where
  carrier := {α | ContDiff ℝ ∞ α}
  zero_mem' := by
    change ContDiff ℝ ∞ (0 : E → E [⋀^Fin n]→L[ℝ] ℝ)
    exact contDiff_const
  add_mem' := by
    intro α η hα hη
    change ContDiff ℝ ∞ α at hα
    change ContDiff ℝ ∞ η at hη
    change ContDiff ℝ ∞ (α + η)
    exact hα.add hη
  smul_mem' := by
    intro c α hα
    change ContDiff ℝ ∞ α at hα
    change ContDiff ℝ ∞ (c • α)
    exact hα.const_smul c

abbrev SmoothForm (n : ℕ) := smoothFormSubmodule E n

variable {E}

theorem smoothForm_contDiff {n : ℕ} (α : SmoothForm E n) :
    ContDiff ℝ ∞ (α : E → E [⋀^Fin n]→L[ℝ] ℝ) := by
  exact α.property

theorem smooth_extDeriv {n : ℕ} (α : SmoothForm E n) :
    ContDiff ℝ ∞ (extDeriv (α : E → E [⋀^Fin n]→L[ℝ] ℝ)) := by
  convert ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff (n := ∞)).comp
    ((smoothForm_contDiff α).fderiv_right (m := ∞) (by simp)) using 1
  funext x
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm

def exteriorDerivative (n : ℕ) : SmoothForm E n →ₗ[ℝ] SmoothForm E (n + 1) where
  toFun α := ⟨extDeriv (α : E → E [⋀^Fin n]→L[ℝ] ℝ), smooth_extDeriv α⟩
  map_add' α η := by
    apply Subtype.ext
    funext x
    exact extDeriv_add
      (((smoothForm_contDiff α).differentiable (by simp)) x)
      (((smoothForm_contDiff η).differentiable (by simp)) x)
  map_smul' c α := by
    apply Subtype.ext
    funext x
    exact extDeriv_smul c (α : E → E [⋀^Fin n]→L[ℝ] ℝ)

@[simp] theorem exteriorDerivative_apply {n : ℕ} (α : SmoothForm E n) (x : E) :
    (exteriorDerivative n α : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) x =
      extDeriv (α : E → E [⋀^Fin n]→L[ℝ] ℝ) x := rfl

theorem exteriorDerivative_squared {n : ℕ} (α : SmoothForm E n) :
    exteriorDerivative (n + 1) (exteriorDerivative n α) = 0 := by
  apply Subtype.ext
  exact extDeriv_extDeriv (smoothForm_contDiff α) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)

theorem exteriorDerivative_comp (n : ℕ) :
    (exteriorDerivative (E := E) (n + 1)).comp (exteriorDerivative n) = 0 := by
  apply LinearMap.ext
  intro α
  exact exteriorDerivative_squared α

end CodexAIGC.MixedHodge.SmoothDifferentialForms
