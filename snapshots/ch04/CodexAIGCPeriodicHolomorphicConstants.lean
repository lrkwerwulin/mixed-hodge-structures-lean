import CodexAIGCHolomorphicCoefficientCalculus
import CodexAIGCHolomorphicChartRealization
import CodexAIGCSNCComplementDense
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace Filter
open scoped Topology

namespace CodexAIGC.PeriodicHolomorphicConstants
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.TateComplexLattice

theorem continuous {X : AnalyticManifold} {V : Opens X.space}
    (f : HolomorphicFunction X V) : Continuous f.val := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := selectedAtlasChart X x.val
  have hx : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
  have hz := HolomorphicChartRealization.value_mem e x.property hx
  have ha := HolomorphicCoefficientCalculus.value_analytic f e _ hz
  have he : ContinuousAt (fun y : V => e.val y.val) x :=
    (e.val.continuousOn.continuousAt (e.val.open_source.mem_nhds hx)).comp continuous_subtype_val.continuousAt
  have hcomp : ContinuousAt (HolomorphicCoefficientCalculus.value f e ∘
      (fun y : V => e.val y.val)) x :=
    ContinuousAt.comp (f := fun y : V => e.val y.val) (x := x) ha.continuousAt he
  apply hcomp.congr
  filter_upwards [continuous_subtype_val.continuousAt (e.val.open_source.mem_nhds hx)] with y hy
  have hz' := HolomorphicChartRealization.value_mem e y.property hy
  rw [Function.comp_apply, HolomorphicCoefficientCalculus.value, dif_pos hz']
  exact congrArg f.val (Subtype.ext (e.val.left_inv hy))

theorem preimage_dense {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) : Dense (Subtype.val ⁻¹' (D.openComplement : Set X.space) : Set V) :=
  (SNCComplementDense.complement D).preimage V.isOpen.isOpenMap_subtype_val

theorem eq_one_of_dense {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {V : Opens X.space} (f : HolomorphicFunction X V)
    (h : ∀ x : V, x.val ∈ D.openComplement → Complex.exp (periodBase * f.val x) = 1) :
    ∀ x : V, Complex.exp (periodBase * f.val x) = 1 := by
  let S : Set V := {x | Complex.exp (periodBase * f.val x) = 1}
  have hS : IsClosed S := isClosed_eq
    (Complex.continuous_exp.comp (continuous_const.mul (continuous f))) continuous_const
  have hsub : closure (Subtype.val ⁻¹' (D.openComplement : Set X.space) : Set V) ⊆ S :=
    closure_minimal (fun x hx => h x hx) hS
  rw [(preimage_dense D V).closure_eq] at hsub
  exact fun x => hsub (Set.mem_univ x)

theorem exp_eq_one (z : ℂ) : Complex.exp (periodBase * z) = 1 ↔ ∃ n : ℤ, z = (n : ℂ) := by
  have hperiod : periodBase = 2 * ↑Real.pi * Complex.I := by norm_num [periodBase]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    rw [← hperiod, mul_comm (n : ℂ)] at hn
    exact ⟨n, mul_left_cancel₀ periodBase_ne_zero hn⟩
  · rintro ⟨n, rfl⟩
    exact Complex.exp_eq_one_iff.mpr ⟨n, by rw [← hperiod, mul_comm]⟩

theorem locally_integer {X : AnalyticManifold} {V : Opens X.space} (f : HolomorphicFunction X V)
    (hf : ∀ y : V, Complex.exp (periodBase * f.val y) = 1) (x : V) :
    ∃ n : ℤ, ∀ᶠ y in 𝓝 x, f.val y = (n : ℂ) := by
  obtain ⟨n, hn⟩ := (exp_eq_one _).mp (hf x)
  refine ⟨n, ?_⟩
  filter_upwards [(continuous f).continuousAt (Metric.ball_mem_nhds (f.val x) one_pos)]
    with y hy
  obtain ⟨m, hm⟩ := (exp_eq_one _).mp (hf y)
  change f.val y ∈ Metric.ball (f.val x) 1 at hy
  rw [Metric.mem_ball, dist_eq_norm, hn, hm, ← Int.cast_sub, Complex.norm_intCast] at hy
  have hsmall : |m - n| < (1 : ℤ) := by
    exact_mod_cast hy
  have hab : |m - n| = 0 := by
    have hn := abs_nonneg (m - n)
    omega
  have hEq : m = n := sub_eq_zero.mp (abs_eq_zero.mp hab)
  simpa only [hEq] using hm

end CodexAIGC.PeriodicHolomorphicConstants

#print axioms CodexAIGC.PeriodicHolomorphicConstants.locally_integer
