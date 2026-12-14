import CodexAIGCSmoothDifferentialForms
import CodexAIGCAlternatingPullbackSmoothness

/-! Prepared genuine smooth pullback and exterior-derivative naturality on
normed-space charts. This is not a global manifold exterior derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.SmoothDifferentialForms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma smooth_pullback (f : E → F) (hf : ContDiff ℝ ∞ f) {n : ℕ}
    (α : SmoothForm F n) :
    ContDiff ℝ ∞ (fun x =>
      ((α : F → F [⋀^Fin n]→L[ℝ] ℝ) (f x)).compContinuousLinearMap (fderiv ℝ f x)) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (m := ∞) (by simp)
  have hop := (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := F) (G := ℝ) (ι := Fin n) ∞).comp hdf
  exact hop.clm_apply ((smoothForm_contDiff α).comp hf)

def pullback (f : E → F) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    SmoothForm F n →ₗ[ℝ] SmoothForm E n where
  toFun α := ⟨fun x =>
    ((α : F → F [⋀^Fin n]→L[ℝ] ℝ) (f x)).compContinuousLinearMap (fderiv ℝ f x),
    smooth_pullback f hf α⟩
  map_add' α β := by
    apply Subtype.ext
    funext x
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ f x)).map_add _ _
  map_smul' c α := by
    apply Subtype.ext
    funext x
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ f x)).map_smul c _

@[simp] lemma pullback_apply (f : E → F) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (α : SmoothForm F n) (x : E) :
    (pullback f hf n α : E → E [⋀^Fin n]→L[ℝ] ℝ) x =
      ((α : F → F [⋀^Fin n]→L[ℝ] ℝ) (f x)).compContinuousLinearMap (fderiv ℝ f x) := rfl

lemma exteriorDerivative_pullback (f : E → F) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (α : SmoothForm F n) :
    exteriorDerivative n (pullback f hf n α) =
      pullback f hf (n+1) (exteriorDerivative n α) := by
  apply Subtype.ext
  funext x
  exact extDeriv_pullback
    (((smoothForm_contDiff α).differentiable (by simp)) (f x)) (hf.contDiffAt) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)

lemma exteriorDerivative_comp_pullback (f : E → F) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    (exteriorDerivative (E := E) n).comp (pullback f hf n) =
      (pullback f hf (n+1)).comp (exteriorDerivative (E := F) n) := by
  apply LinearMap.ext
  intro α
  exact exteriorDerivative_pullback f hf n α

end CodexAIGC.MixedHodge.SmoothDifferentialForms
