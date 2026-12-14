import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false

open ContinuousLinearMap

namespace CodexAIGC.ComplexAnalysis

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The derivative block from the first input to the first output. -/
def firstDerivativeBlock (D : (E × H) →L[ℂ] (E × K)) : E →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E K).comp (D.comp (ContinuousLinearMap.inl ℂ E H))

private def coordinateReplacementDerivative (D : (E × H) →L[ℂ] (E × K)) :
    (E × H) →L[ℂ] (E × H) :=
  ((ContinuousLinearMap.fst ℂ E K).comp D).prod (ContinuousLinearMap.snd ℂ E H)

private def upperRightBlock (D : (E × H) →L[ℂ] (E × K)) : H →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E K).comp (D.comp (ContinuousLinearMap.inr ℂ E H))

private theorem coordinateReplacementDerivative_apply
    (D : (E × H) →L[ℂ] (E × K)) (x : E) (y : H) :
    coordinateReplacementDerivative D (x, y) =
      (firstDerivativeBlock D x + upperRightBlock D y, y) := by
  apply Prod.ext
  · change (D (x, y)).1 = (D (x, 0)).1 + (D (0, y)).1
    have h : (x, y) = (x, (0 : H)) + ((0 : E), y) := by simp
    rw [h, map_add]
    rfl
  · rfl

private theorem coordinateReplacementDerivative_bijective
    (D : (E × H) →L[ℂ] (E × K)) (hD : Function.Bijective (firstDerivativeBlock D)) :
    Function.Bijective (coordinateReplacementDerivative D) := by
  constructor
  · rintro ⟨x, y⟩ ⟨u, v⟩ he
    rw [coordinateReplacementDerivative_apply, coordinateReplacementDerivative_apply] at he
    have hy : y = v := congrArg Prod.snd he
    subst v
    have hx : firstDerivativeBlock D x + upperRightBlock D y =
        firstDerivativeBlock D u + upperRightBlock D y := congrArg Prod.fst he
    exact Prod.ext (hD.1 (add_right_cancel hx)) rfl
  · rintro ⟨x, y⟩
    obtain ⟨u, hu⟩ := hD.2 (x - upperRightBlock D y)
    refine ⟨(u, y), ?_⟩
    rw [coordinateReplacementDerivative_apply, hu, sub_add_cancel]

/-- Replace the first coordinates by the first output of an analytic map
whose derivative in those coordinates is invertible. The replacement is a
local homeomorphism with analytic inverse at the image point. -/
theorem exists_analytic_firstCoordinateReplacement [CompleteSpace E] [CompleteSpace H]
    {F : E × H → E × K} {p : E × H}
    (hF : AnalyticAt ℂ F p) (hD : Function.Bijective (firstDerivativeBlock (fderiv ℂ F p))) :
    ∃ c : OpenPartialHomeomorph (E × H) (E × H), p ∈ c.source ∧
      (∀ x, c x = ((F x).1, x.2)) ∧
      AnalyticAt ℂ c.symm (c p) ∧
      Function.Bijective (fderiv ℂ c p) := by
  let f : E × H → E × H := fun x => ((F x).1, x.2)
  let D := fderiv ℂ F p
  let L := coordinateReplacementDerivative D
  have hL := coordinateReplacementDerivative_bijective D hD
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL.1)
    (LinearMap.range_eq_top.mpr hL.2)
  have hA : (A : _ →L[ℂ] _) = L := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hd : HasStrictFDerivAt f (A : _ →L[ℂ] _) p := by
    rw [hA]
    exact hF.hasStrictFDerivAt.fst.prodMk hasStrictFDerivAt_snd
  let c := hd.toOpenPartialHomeomorph f
  have hc : p ∈ c.source := hd.mem_toOpenPartialHomeomorph_source
  have han : AnalyticAt ℂ f p :=
    (((ContinuousLinearMap.fst ℂ E K).analyticAt (F p)).comp hF).prod
      ((ContinuousLinearMap.snd ℂ E H).analyticAt p)
  exact ⟨c, hc, fun _ => rfl, c.analyticAt_symm' hc han hd.hasFDerivAt.fderiv,
    hd.hasFDerivAt.fderiv.symm ▸ A.bijective⟩

#print axioms exists_analytic_firstCoordinateReplacement

end CodexAIGC.ComplexAnalysis
