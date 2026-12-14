import CodexAIGCAnalyticZariskiPoint
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable (A : Type) [CommRing A] [Algebra ℂ A]
variable {T : Type} (e : T → A →ₐ[ℂ] ℂ) (r : A)

abbrev localizedEvaluation (t : { t : T // e t r ≠ 0 }) : Localization.Away r →+* ℂ :=
  Localization.awayLift (e t.val).toRingHom r (isUnit_iff_ne_zero.mpr t.property)

theorem localizedEvaluation_comp (t : { t : T // e t r ≠ 0 }) :
    (localizedEvaluation A e r t).comp (algebraMap A (Localization.Away r)) = (e t.val).toRingHom :=
  IsLocalization.Away.lift_comp r (isUnit_iff_ne_zero.mpr t.property)

variable [TopologicalSpace T]

/-- The evaluation of any element of an affine localization is continuous
on the distinguished open of complex points, via its fraction expression. -/
theorem continuous_localizedEvaluation
    (he : ∀ a : A, Continuous fun t => e t a) (b : Localization.Away r) :
    Continuous (fun t : { t : T // e t r ≠ 0 } => localizedEvaluation A e r t b) := by
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj r b
  have hEq (t : { t : T // e t r ≠ 0 }) :
      localizedEvaluation A e r t b = e t.val a / (e t.val r)^n := by
    apply (eq_div_iff (pow_ne_zero n t.property)).2
    have ht := congrArg (localizedEvaluation A e r t) h
    have hl (x : A) :
        localizedEvaluation A e r t (algebraMap A (Localization.Away r) x) = e t.val x :=
      DFunLike.congr_fun (localizedEvaluation_comp A e r t) x
    simp only [map_mul, map_pow] at ht
    rwa [hl, hl] at ht
  simp only [hEq]
  exact ((he a).comp continuous_subtype_val).div (((he r).comp continuous_subtype_val).pow n)
    (fun t => pow_ne_zero n t.property)

#print axioms localizedEvaluation_comp
#print axioms continuous_localizedEvaluation

end CodexAIGC.AffineAnalyticPoints
