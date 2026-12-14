import CodexAIGCPeriodicHolomorphicConstants
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace

namespace CodexAIGCLocalHolomorphicLog
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.TateComplexLattice

theorem local_preimage {X : AnalyticManifold} {V : Opens X.space} (f : HolomorphicFunction X V)
    (x : V) (hx : f.val x ≠ 0) :
    ∃ (W : Opens X.space) (_ : x.val ∈ W) (h : W ≤ V) (g : HolomorphicFunction X W),
      ∀ y : W, Complex.exp (periodBase * g.val y) = f.val ⟨y.val, h y.property⟩ := by
  let c := f.val x
  let N : Set V := (fun y => f.val y / c) ⁻¹' Complex.slitPlane
  have hN : IsOpen N :=
    Complex.isOpen_slitPlane.preimage ((CodexAIGC.PeriodicHolomorphicConstants.continuous f).div_const c)
  have hxN : x ∈ N := by
    change c / c ∈ Complex.slitPlane
    rw [div_self hx]
    exact Complex.one_mem_slitPlane
  let W : Opens X.space := ⟨Subtype.val '' N, V.isOpen.isOpenMap_subtype_val _ hN⟩
  have hWV : W ≤ V := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hmem (y : W) : (functionRestrict X hWV f).val y / c ∈ Complex.slitPlane := by
    obtain ⟨v, hv, he⟩ := y.property
    have hy : (⟨y.val, hWV y.property⟩ : V) = v := Subtype.ext he.symm
    change f.val ⟨y.val, hWV y.property⟩ / c ∈ Complex.slitPlane
    rw [hy]
    exact hv
  let F (z : ℂ) := periodBase⁻¹ * (Complex.log c + Complex.log (z / c))
  have hF (y : W) : AnalyticAt ℂ F ((functionRestrict X hWV f).val y) := by
    apply analyticAt_const.mul
    apply analyticAt_const.add
    have hd : AnalyticAt ℂ (fun z : ℂ => z / c) ((functionRestrict X hWV f).val y) :=
      analyticAt_id.div_const
    exact (analyticAt_clog (hmem y)).comp (f := fun z : ℂ => z / c) hd
  let g := CodexAIGC.MixedHodge.HolomorphicFunctionComposition.map X W
    (functionRestrict X hWV f) F hF
  refine ⟨W, ⟨x, hxN, rfl⟩, hWV, g, ?_⟩
  intro y
  let z := f.val ⟨y.val, hWV y.property⟩
  have hzc : z / c ∈ Complex.slitPlane := hmem y
  have hc : c ≠ 0 := hx
  change Complex.exp (periodBase * (periodBase⁻¹ * (Complex.log c + Complex.log (z / c)))) = z
  rw [← mul_assoc, mul_inv_cancel₀ periodBase_ne_zero, one_mul, Complex.exp_add,
    Complex.exp_log hc, Complex.exp_log (Complex.slitPlane_ne_zero hzc)]
  field_simp

end CodexAIGCLocalHolomorphicLog

#print axioms CodexAIGCLocalHolomorphicLog.local_preimage
