import CodexAIGCRadialIntegrandHomotopyIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual time-derivative term integrates to η(x)
by the native vector-valued fundamental theorem of calculus. -/
noncomputable section
open scoped ContDiff Topology Interval
namespace CodexAIGC.MixedHodge.RadialForms
open Set Metric ContinuousAlternatingMap MeasureTheory
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {n : ℕ}
attribute [local instance 2000] NormedAddCommGroup.toAddCommGroup
attribute [local instance 2000] AddCommGroup.toAddCommMonoid
local instance (priority := 2000) (A : Type*) [NormedAddCommGroup A] : TopologicalSpace A :=
  (inferInstance : NormedAddCommGroup A).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
attribute [local instance 2000] NormedSpace.toModule
attribute [local instance 2000] PseudoMetricSpace.toUniformSpace
attribute [local instance 2000] UniformSpace.toTopologicalSpace

omit [FiniteDimensional ℝ E] in
lemma radial_timeIntegral_eq {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U)
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U)
    {x : E} (hx : x ∈ U) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (((n + 1 : ℕ) : ℝ) * t ^ n) • η (t • x) +
        t ^ (n + 1) • (fderiv ℝ η (t • x)) x) = η x := by
  obtain ⟨ε, hε, htube⟩ := radial_closedBall_tube hU hstar hx
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ U :=
    htube t ht x (mem_closedBall_self (le_of_lt hε))
  have hp : ContinuousOn (fun t : ℝ => t • x) (Icc (0 : ℝ) 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hc := hη.continuousOn.comp hp hmem
  have hd := (hη.continuousOn_fderiv_of_isOpen hU (by simp)).comp hp hmem
  have hdc := hd.clm_apply (continuousOn_const (c := x))
  have hi : IntervalIntegrable
      (fun t : ℝ => (((n + 1 : ℕ) : ℝ) * t ^ n) • η (t • x) +
        t ^ (n + 1) • (fderiv ℝ η (t • x)) x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact ((continuousOn_const.mul (continuous_id.pow n).continuousOn).smul hc).add
      ((continuous_id.pow (n + 1)).continuousOn.smul hdc)
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t ^ (n + 1) • η (t • x))
    (f' := fun t : ℝ => (((n + 1 : ℕ) : ℝ) * t ^ n) • η (t • x) +
      t ^ (n + 1) • (fderiv ℝ η (t • x)) x)
    (fun t ht => radialTime_hasDerivAt η t x _
      ((hη.contDiffAt (hU.mem_nhds (hmem t (by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht)))).differentiableAt (by simp)).hasFDerivAt)
    hi
  have hz : (0 : ℝ) • η (0 : E) = 0 := by
    ext v
    change (0 : ℝ) • η (0 : E) v = 0
    exact zero_smul ℝ _
  simpa only [one_pow, one_smul, zero_pow (Nat.succ_ne_zero n), zero_smul, hz, sub_zero] using hr

end CodexAIGC.MixedHodge.RadialForms





