import CodexAIGCHolomorphicChartRealization
import CodexAIGCHolomorphicConstantAugmentation
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Metric Set TopologicalSpace
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.HolomorphicLocalConstants
open MixedHodge.PetersSteenbrink.Ch04 HolomorphicChartRealization

private theorem scalarDerivative_zero {X : AnalyticManifold} (a : Coordinates X → Alt X 0)
    {z : Coordinates X} (ha : AnalyticAt ℂ a z) (hz : extDeriv a z = 0) :
    fderiv ℂ (fun w => a w Fin.elim0) z = 0 := by
  ext v
  let args : Fin (0+1) → Coordinates X := fun _ => v
  have h := congrArg (fun m : Alt X (0+1) => m args) hz
  rw [extDeriv_apply ha.differentiableAt] at h
  have hu : (0 : Fin 1).removeNth args = (Fin.elim0 : Fin 0 → Coordinates X) :=
    Subsingleton.elim _ _
  change (∑ i : Fin 1, (-1 : ℤ) ^ i.val •
    fderiv ℂ (fun w => a w (i.removeNth args)) z (args i)) = 0 at h
  rw [Fin.sum_univ_one, hu] at h
  simpa only [Fin.val_zero, pow_zero, one_smul, args, ContinuousLinearMap.zero_apply] using h

theorem locally_constant {X : AnalyticManifold} (V : Opens X.space) (x : X.space) (hx : x ∈ V)
    (a : HolomorphicForm X V 0) (ha : formDerivative X V 0 a = 0) :
    ∃ (O : Opens X.space) (_ : x ∈ O) (hOV : O ≤ V) (c : ℂ),
      formRestrict X hOV 0 a = holomorphicConstantForm X O c := by
  let e : Chart X := ⟨Classical.choose (X.covers x), (Classical.choose_spec (X.covers x)).1⟩
  have he : x ∈ e.val.source := (Classical.choose_spec (X.covers x)).2
  let z₀ := e.val x
  have hz₀ : z₀ ∈ chartDomain X V e := value_mem e hx he
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (domain_open (V := V) e) z₀ hz₀
  let B := ball z₀ r
  let s (z : Coordinates X) := a.val e z Fin.elim0
  have hs : DifferentiableOn ℂ s B := fun z hz =>
    ((a.property.2 e z (hsub hz)).differentiableAt.continuousAlternatingMap_apply_const
      Fin.elim0).differentiableWithinAt
  have hsd (z : Coordinates X) (hz : z ∈ B) : fderivWithin ℂ s B z = 0 := by
    rw [fderivWithin_of_isOpen isOpen_ball hz]
    apply scalarDerivative_zero (a.val e) (a.property.2 e z (hsub hz))
    have h := congrArg (fun b : HolomorphicForm X V 1 => b.val e z) ha
    change (if z ∈ chartDomain X V e then extDeriv (a.val e) z else 0) = 0 at h
    rwa [if_pos (hsub hz)] at h
  let O : Opens X.space := ⟨e.val.source ∩ e.val ⁻¹' B, e.val.isOpen_inter_preimage isOpen_ball⟩
  have ho : x ∈ O := ⟨he, mem_ball_self hr⟩
  have hOV : O ≤ V := by
    intro y hy
    have h := (hsub hy.2).2
    change e.val.symm (e.val y) ∈ interior (V : Set X.space) at h
    rwa [e.val.left_inv hy.1, V.isOpen.interior_eq] at h
  have hOe : (O : Set X.space) ⊆ e.val.source := fun _ h => h.1
  refine ⟨O, ho, hOV, s z₀, ext_on_chart e hOe ?_⟩
  intro z hz
  have ho' := interior_subset hz.2
  have hB : e.val (e.val.symm z) ∈ B := ho'.2
  rw [e.val.right_inv hz.1] at hB
  have eq := (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero hs hsd hB (mem_ball_self hr)
  change (if z ∈ chartDomain X O e then a.val e z else 0) = (holomorphicConstantForm X O (s z₀)).val e z
  rw [if_pos hz]
  ext v
  have hv : v = (Fin.elim0 : Fin 0 → Coordinates X) := Subsingleton.elim _ _
  rw [hv]
  have hC : (holomorphicConstantForm X O (s z₀)).val e z Fin.elim0 = s z₀ :=
    (Classical.choose_spec (exists_holomorphicConstantForm X O (s z₀))).1 e z hz _
  exact eq.trans hC.symm

end CodexAIGC.HolomorphicLocalConstants

#print axioms CodexAIGC.HolomorphicLocalConstants.locally_constant
