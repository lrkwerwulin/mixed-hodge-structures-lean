import CodexAIGCCompactParameterIntegralSmoothness
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the genuine radial Bochner homotopy
integral on an open star-shaped domain, derived from joint smoothness and
compact tubes. The homotopy identity and closed-form exactness are not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology Interval
namespace CodexAIGC.MixedHodge.RadialForms
open Set Metric ContinuousAlternatingMap
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {n : ℕ}

/-- The actual radial insertion integrand, including the endpoint t=0. -/
def radialIntegrand (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F)
    (p : ℝ × E) : E [⋀^Fin n]→L[ℝ] F :=
  p.1 ^ n • (η (p.1 • p.2)).curryLeft p.2

/-- Actual Bochner interval integral, rather than an abstract primitive. -/
def radialHomotopy (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F)
    (x : E) : E [⋀^Fin n]→L[ℝ] F :=
  ∫ t : ℝ in (0 : ℝ)..1, radialIntegrand η (t, x)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma radialIntegrand_contDiffOn {U : Set E}
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U) :
    ContDiffOn ℝ ∞ (radialIntegrand η)
      {p : ℝ × E | p.1 • p.2 ∈ U} := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × E => p.1 • p.2) :=
    contDiff_fst.smul contDiff_snd
  have hw := hη.comp hr.contDiffOn (fun p hp => hp)
  have hC : ContDiff ℝ ∞
      (fun a : E [⋀^Fin (n + 1)]→L[ℝ] F => a.curryLeft) := by
    apply IsBoundedLinearMap.contDiff
    exact { map_add := curryLeft_add
            map_smul := curryLeft_smul
            bound := ⟨1, zero_lt_one, fun a => by simp [norm_curryLeft]⟩ }
  have hc : ContDiffOn ℝ ∞
      (fun p : ℝ × E => (η (p.1 • p.2)).curryLeft)
      {p : ℝ × E | p.1 • p.2 ∈ U} :=
    hC.comp_contDiffOn hw
  exact (contDiff_fst.pow n).contDiffOn.smul
    (hc.clm_apply contDiff_snd.contDiffOn)

/-- The radial integral is genuinely C∞. Finite-dimensional compactness is
used only for uniform local domination; the form values can be Banach-valued. -/
theorem radialHomotopy_contDiffOn {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U)
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U) :
    ContDiffOn ℝ ∞ (radialHomotopy η) U := by
  let Ω : Set (ℝ × E) := {p | p.1 • p.2 ∈ U}
  have hΩ : IsOpen Ω := hU.preimage (continuous_fst.smul continuous_snd)
  have hg : ContDiffOn ℝ ∞ (radialIntegrand η) Ω :=
    radialIntegrand_contDiffOn η hη
  intro x hx
  obtain ⟨ε, hε, htube⟩ := radial_closedBall_tube hU hstar hx
  have hsub : Icc (0 : ℝ) 1 ×ˢ ball x ε ⊆ Ω := by
    intro p hp
    exact htube p.1 hp.1 p.2 (ball_subset_closedBall hp.2)
  have hi := compact_parameter_integral_contDiffOn hΩ isOpen_ball
    (radialIntegrand η) hg hsub
  exact (hi.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hε))).contDiffWithinAt

end CodexAIGC.MixedHodge.RadialForms







