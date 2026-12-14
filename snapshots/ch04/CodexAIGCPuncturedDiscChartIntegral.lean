import CodexAIGCPuncturedDiscEulerOperator
import CodexAIGCPuncturedDiscEulerRegular

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.PuncturedDiscEulerOperator

open PuncturedDiscDescent PuncturedDiscEulerSplit

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private def pullback (e : E ≃L[ℂ] F) {U : Set E} {V : Set F}
    (h : ∀ x : E, x ∈ U ↔ e x ∈ V) (f : functions V) : functions U where
  val := f.val ∘ e
  property := ⟨fun x hx => (f.property.1 (e x) ((h x).1 hx)).comp
    (f := e) (e.toContinuousLinearMap.analyticAt x),
    fun x hx => f.property.2 (e x) (fun hv => hx ((h x).2 hv))⟩

/-- The split chart transports the actual spaces of holomorphic sections
and their zero extensions linearly. -/
def changeCoordinates (e : E ≃L[ℂ] F) {U : Set E} {V : Set F}
    (h : ∀ x : E, x ∈ U ↔ e x ∈ V) : functions U ≃ₗ[ℂ] functions V where
  toFun := pullback e.symm (fun y => by simpa only [e.apply_symm_apply] using (h (e.symm y)).symm)
  invFun := pullback e h
  left_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val (e.symm_apply_apply x)
  right_inv f := by
    apply Subtype.ext
    funext y
    exact congrArg f.val (e.apply_symm_apply y)
  map_add' f g := rfl
  map_smul' c f := rfl

theorem changeCoordinates_value (e : E ≃L[ℂ] F) {U : Set E} {V : Set F}
    (h : ∀ x : E, x ∈ U ↔ e x ∈ V) (f : functions U) (y : F) :
    (changeCoordinates e h f).val y = f.val (e.symm y) := rfl

variable {r : ℝ} {P : Set E} {z₀ : ℂ}

def integral (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r) :
    functions (P ×ˢ puncturedDisc r) →ₗ[ℂ] functions (P ×ˢ puncturedDisc r) :=
  (LinearMap.snd ℂ _ _).comp (split hP hr hz₀)

theorem integral_value (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (P ×ˢ puncturedDisc r)) :
    integral hP hr hz₀ f = (split hP hr hz₀ f).2 := rfl

/-- Integrate in the distinguished coordinate of the actual coordinate chart. -/
def chartIntegral (e : F ≃L[ℂ] E × ℂ) {U : Set F}
    (hU : ∀ x, x ∈ U ↔ e x ∈ P ×ˢ puncturedDisc r)
    (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r) :
    functions U →ₗ[ℂ] functions U :=
  let L := changeCoordinates e hU
  L.symm.toLinearMap.comp ((integral hP hr hz₀).comp L.toLinearMap)

theorem chartIntegral_value (e : F ≃L[ℂ] E × ℂ) {U : Set F}
    (hU : ∀ x, x ∈ U ↔ e x ∈ P ×ˢ puncturedDisc r)
    (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions U) (x : F) :
    (chartIntegral e hU hP hr hz₀ f).val x =
      (split hP hr hz₀ (changeCoordinates e hU f)).2.val (e x) := rfl

theorem integral_extends {d : ℕ} (i : Fin (d+1)) {P₀ : Set (CoordinateDivisionCoefficients.E d)}
    (hP : IsOpen P₀) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (P₀ ×ˢ puncturedDisc r)) {G : CoordinateDivisionCoefficients.E d × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (P₀ ×ˢ ball (0 : ℂ) r))
    (h : EqOn f.val G (P₀ ×ˢ puncturedDisc r)) :
    ∃ H : CoordinateDivisionCoefficients.E d × ℂ → ℂ,
      AnalyticOnNhd ℂ H (P₀ ×ˢ ball (0 : ℂ) r) ∧
        EqOn (integral hP hr hz₀ f).val H (P₀ ×ˢ puncturedDisc r) := by
  obtain ⟨S⟩ := Data.nonempty hr hP f.property.1 hz₀
  obtain ⟨_,H,hH,hres⟩ := (S.congr h).regular i hr hP hG
  exact ⟨H,hH,(split_values hP hr hz₀ f S).2.trans hres.symm⟩

#print axioms chartIntegral_value
#print axioms integral_extends

end CodexAIGC.PuncturedDiscEulerOperator
