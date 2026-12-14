import CodexAIGCRadialSpatialDerivative
import CodexAIGCRadialTimeIntegral

/-! Genuine positive-degree radial homotopy on an open
star-shaped finite-dimensional domain. The actual integral, smoothness,
finite alternating sum, and vector-valued FTC are used; none is assumed. -/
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

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private lemma alternatize_continuous (m : ℕ) :
    Continuous (fun A : E →L[ℝ] E [⋀^Fin m]→L[ℝ] F => alternatizeUncurryFin A) := by
  apply IsBoundedLinearMap.continuous (𝕜 := ℝ)
  exact { map_add := alternatizeUncurryFin_add
          map_smul := fun r A => alternatizeUncurryFin_smul r A
          bound := ⟨((m + 1 : ℕ) : ℝ), by positivity,
            fun A => by simpa only [Nat.cast_add, Nat.cast_one] using norm_alternatizeUncurryFin_le A⟩ }

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private lemma curryLeft_continuous (m : ℕ) :
    Continuous (fun a : E [⋀^Fin (m + 1)]→L[ℝ] F => a.curryLeft) := by
  apply IsBoundedLinearMap.continuous (𝕜 := ℝ)
  exact { map_add := curryLeft_add
          map_smul := curryLeft_smul
          bound := ⟨1, zero_lt_one, fun a => by simp [norm_curryLeft]⟩ }

/-- The actual positive-degree homotopy formula. -/
theorem radialHomotopy_formula {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U)
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U)
    {x : E} (hx : x ∈ U) :
    extDeriv (radialHomotopy η) x + radialHomotopy (extDeriv η) x = η x := by
  let Ω : Set (ℝ × E) := {p | p.1 • p.2 ∈ U}
  have hΩ : IsOpen Ω := hU.preimage (continuous_fst.smul continuous_snd)
  have hg : ContDiffOn ℝ ∞ (radialIntegrand η) Ω := radialIntegrand_contDiffOn η hη
  obtain ⟨ε, hε, htube⟩ := radial_closedBall_tube hU hstar hx
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ U :=
    htube t ht x (mem_closedBall_self (le_of_lt hε))
  have hsub : Icc (0 : ℝ) 1 ×ˢ ball x ε ⊆ Ω := by
    intro p hp
    exact htube p.1 hp.1 p.2 (ball_subset_closedBall hp.2)
  have hdx := compact_parameter_integral_extDeriv hΩ isOpen_ball
    (radialIntegrand η) hg hsub (mem_ball_self hε)
  let A (t : ℝ) := alternatizeUncurryFin (parameterDerivative (radialIntegrand η) (t, x))
  let B (t : ℝ) := radialIntegrand (extDeriv η) (t, x)
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      A t + B t = (((n + 1 : ℕ) : ℝ) * t ^ n) • η (t • x) +
        t ^ (n + 1) • (fderiv ℝ η (t • x)) x := by
    dsimp [A, B, radialIntegrand]
    rw [parameterDerivative_eq_fderiv_slice hΩ (radialIntegrand η) hg (hmem t ht)]
    exact radial_integrand_homotopy_identity η t x
      ((hη.contDiffAt (hU.mem_nhds (hmem t ht))).differentiableAt (by simp))
  have hp : ContinuousOn (fun t : ℝ => (t, x)) (Icc (0 : ℝ) 1) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hA : ContinuousOn A (Icc (0 : ℝ) 1) :=
    (alternatize_continuous n).comp_continuousOn
      ((parameterDerivative_contDiffOn hΩ (radialIntegrand η) hg).continuousOn.comp hp
        (fun t ht => hmem t ht))
  have hds : ContinuousOn (extDeriv η) U :=
    (alternatize_continuous (n + 1)).comp_continuousOn
      (hη.continuousOn_fderiv_of_isOpen hU (by simp))
  have htime : ContinuousOn (fun t : ℝ => t • x) (Icc (0 : ℝ) 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hB : ContinuousOn B (Icc (0 : ℝ) 1) :=
    (continuous_id.pow (n + 1)).continuousOn.smul
      (((curryLeft_continuous (n + 1)).comp_continuousOn
        (hds.comp htime hmem)).clm_apply continuousOn_const)
  have hiA : IntervalIntegrable A volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hA
  have hiB : IntervalIntegrable B volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hB
  change extDeriv (fun y => ∫ t : ℝ in (0 : ℝ)..1, radialIntegrand η (t, y)) x +
    (∫ t : ℝ in (0 : ℝ)..1, B t) = η x
  rw [hdx, ← intervalIntegral.integral_add hiA hiB]
  calc
    (∫ t : ℝ in (0 : ℝ)..1, A t + B t) =
        ∫ t : ℝ in (0 : ℝ)..1,
          (((n + 1 : ℕ) : ℝ) * t ^ n) • η (t • x) +
            t ^ (n + 1) • (fderiv ℝ η (t • x)) x :=
      intervalIntegral.integral_congr (fun t ht => hpoint t
        (by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht))
    _ = η x := radial_timeIntegral_eq hU hstar η hη hx

/-- Every genuinely closed positive-degree smooth form has the actual smooth
radial primitive. The primitive is constructed; exactness is not assumed. -/
theorem radialHomotopy_closed {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U)
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U)
    (hclosed : ∀ x ∈ U, extDeriv η x = 0) {x : E} (hx : x ∈ U) :
    extDeriv (radialHomotopy η) x = η x := by
  have hf := radialHomotopy_formula hU hstar η hη hx
  have hk : radialHomotopy (extDeriv η) x = 0 := by
    unfold radialHomotopy
    apply intervalIntegral.integral_zero_ae
    apply Filter.Eventually.of_forall
    intro t ht
    obtain ⟨ε, hε, htube⟩ := radial_closedBall_tube hU hstar hx
    have hm := htube t
      (by rw [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht; exact ⟨le_of_lt ht.1, ht.2⟩)
      x (mem_closedBall_self (le_of_lt hε))
    simp [radialIntegrand, hclosed (t • x) hm]
  simpa only [hk, add_zero] using hf

end CodexAIGC.MixedHodge.RadialForms




