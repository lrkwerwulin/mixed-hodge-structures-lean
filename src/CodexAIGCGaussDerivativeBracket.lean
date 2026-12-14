import CodexAIGCOneParameterOperatorODE
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The remaining sl2 bracket is derived by twice differentiating the
actual Gauss relation. The relation is an identity of group curves, not
an assumed infinitesimal bracket. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CodexAIGC.MixedHodge
open scoped Topology
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem bracket_of_gauss_relation (U V R : ℝ → A) (E F H : A)
    (hUone : U 0 = 1) (hVone : V 0 = 1) (hRone : R 0 = 1)
    (hU : ∀ s, HasDerivAt U (E * U s) s)
    (hV : HasDerivAt V F 0) (hR : HasDerivAt R H 0)
    (hgauss : ∀ s t : ℝ, 0 < 1 + s * t →
      U s * V t = V (t / (1 + s * t)) * R (Real.log (1 + s * t)) *
        U (s / (1 + s * t))) : E * F - F * E = H := by
  have hfirst (s : ℝ) : U s * F =
      F * U s + (s • H) * U s + (-(s * s) • E) * U s := by
    have hq : CanonicalRealDerivativeAt (fun t : ℝ => 1 + s * t) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add 1
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + s * t :=
      hq.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 1 + s * 0 by norm_num))
    have hrat : CanonicalRealDerivativeAt (fun t : ℝ => t / (1 + s * t)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_div hq (by norm_num)
    have hinv : CanonicalRealDerivativeAt (fun t : ℝ => s / (1 + s * t))
        (-(s * s)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) s).fun_div hq (by norm_num)
    have hlog : CanonicalRealDerivativeAt (fun t : ℝ => Real.log (1 + s * t)) s 0 := by
      have hl : CanonicalRealDerivativeAt Real.log 1 (1 + s * 0) := by
        simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
      simpa only [Function.comp_def, one_mul] using hl.comp 0 hq
    have hV' : HasDerivAt (fun t : ℝ => V (t / (1 + s * t))) F 0 := by
      have hv : HasDerivAt V F (0 / (1 + s * 0)) := by simpa using hV
      simpa only [Function.comp_def, one_smul] using hv.scomp 0 hrat
    have hR' : HasDerivAt (fun t : ℝ => R (Real.log (1 + s * t))) (s • H) 0 := by
      have hr : HasDerivAt R H (Real.log (1 + s * 0)) := by simpa using hR
      simpa only [Function.comp_def] using hr.scomp 0 hlog
    have hU' : HasDerivAt (fun t : ℝ => U (s / (1 + s * t)))
        (-(s * s) • (E * U s)) 0 := by
      have hu : HasDerivAt U (E * U s) (s / (1 + s * 0)) := by simpa using hU s
      simpa only [Function.comp_def] using hu.scomp 0 hinv
    have hright : HasDerivAt (fun t : ℝ =>
        V (t / (1 + s * t)) * R (Real.log (1 + s * t)) * U (s / (1 + s * t)))
        (F * U s + (s • H) * U s + (-(s * s) • E) * U s) 0 := by
      convert (hV'.mul hR').mul hU' using 1
      all_goals first | rfl | simp [hVone, hRone, add_mul]
    have he : (fun t : ℝ => U s * V t) =ᶠ[𝓝 0]
        (fun t : ℝ => V (t / (1 + s * t)) * R (Real.log (1 + s * t)) *
          U (s / (1 + s * t))) := hpos.mono (fun t ht => hgauss s t ht)
    exact ((hV.const_mul (U s)).congr_of_eventuallyEq he.symm).unique hright
  have hU0 : HasDerivAt U E 0 := by simpa only [hUone, mul_one] using hU 0
  have hsH : HasDerivAt (fun s : ℝ => (s • H) * U s) H 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const H).mul hU0 using 1
    all_goals first | rfl | simp [hUone]
  have hsE : HasDerivAt (fun s : ℝ => (-(s * s) • E) * U s) 0 0 := by
    have hs : CanonicalRealDerivativeAt (fun s : ℝ => -(s * s)) 0 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).neg using 1
      all_goals first | rfl | simp
    convert (hs.smul_const E).mul hU0 using 1
    all_goals first | rfl | simp [hUone]
  have hr : HasDerivAt (fun s : ℝ =>
      F * U s + (s • H) * U s + (-(s * s) • E) * U s) (F * E + H) 0 := by
    convert ((hU0.const_mul F).add hsH).add hsE using 1
    all_goals first | rfl | simp
  have hl := hU0.mul_const F
  have he : (fun s : ℝ => U s * F) = (fun s : ℝ =>
      F * U s + (s • H) * U s + (-(s * s) • E) * U s) := funext hfirst
  rw [he] at hl
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hl.unique hr)

end CodexAIGC.MixedHodge
