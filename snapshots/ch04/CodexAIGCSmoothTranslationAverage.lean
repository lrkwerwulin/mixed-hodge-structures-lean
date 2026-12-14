import CodexAIGCConstantVectorFormContraction
import CodexAIGCRadialExteriorIntegralExchange
import CodexAIGCRadialSpatialDerivative
import CodexAIGCCompactParameterIntegralSmoothness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ContDiff Interval

namespace CodexAIGCSmoothTranslationAverage

open CodexAIGC.ConstantVectorFormContraction
open CodexAIGC.MixedHodge.RadialForms

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℕ}

def average (v : E) (η : E → E [⋀^Fin (p+1)]→L[ℝ] F) (x : E) :
    E [⋀^Fin (p+1)]→L[ℝ] F := ∫ t : ℝ in (0 : ℝ)..1, η (x + t • v)

private def integrand (v : E) (η : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (z : ℝ × E) : E [⋀^Fin p]→L[ℝ] F := (1 - z.1) • contraction v (η (z.2 + z.1 • v))

def homotopy (v : E) (η : E → E [⋀^Fin (p+1)]→L[ℝ] F) (x : E) :
    E [⋀^Fin p]→L[ℝ] F := ∫ t : ℝ in (0 : ℝ)..1, integrand v η (t,x)

private theorem translation_periodic {U : Set E} (v : E) (η : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (hTrans : ∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U)
    (hPeriod : ∀ x ∈ U, η (x + v) = η x) {x : E} (hx : x ∈ U) :
    Function.Periodic (fun t : ℝ => η (x + t • v)) 1 := by
  intro t
  change η (x + (t + 1) • v) = η (x + t • v)
  rw [add_smul, one_smul, ← add_assoc]
  exact hPeriod _ (hTrans x hx t)

/-- Averaging a periodic form makes it invariant under real translations
in that direction. -/
theorem average_invariant {U : Set E} (v : E) (η : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (hTrans : ∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U)
    (hPeriod : ∀ x ∈ U, η (x + v) = η x) {x : E} (hx : x ∈ U) (a : ℝ) :
    average v η (x + a • v) = average v η x := by
  let g (t : ℝ) := η (x + t • v)
  have hg : Function.Periodic g 1 := translation_periodic v η hTrans hPeriod hx
  have hTime : (fun t : ℝ => η ((x + a • v) + t • v)) = fun t => g (t + a) := by
    funext t
    simp only [g, add_smul, add_comm, add_assoc]
  rw [average, hTime, intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm (1 : ℝ) a, average, g] using hg.intervalIntegral_add_eq a 0

set_option maxHeartbeats 1600000 in
/-- The genuine smooth homotopy between a closed form and its average
along a translation direction. -/
theorem closed_homotopy {U : Set E} (hU : IsOpen U)
    (v : E) (η : E → E [⋀^Fin (p+1)]→L[ℝ] F)
    (hTrans : ∀ x ∈ U, ∀ t : ℝ, x + t • v ∈ U)
    (hη : ContDiffOn ℝ ∞ η U) (hClosed : EqOn (extDeriv η) 0 U) :
    ContDiffOn ℝ ∞ (homotopy v η) U ∧
      EqOn (extDeriv (homotopy v η)) (fun x => average v η x - η x) U := by
  let trans (z : ℝ × E) := z.2 + z.1 • v
  let Ω := trans ⁻¹' U
  have ht : ContDiff ℝ ∞ trans := contDiff_snd.add (contDiff_fst.smul contDiff_const)
  have hΩ : IsOpen Ω := hU.preimage ht.continuous
  have hTube : Icc (0 : ℝ) 1 ×ˢ U ⊆ Ω := fun z hz => hTrans z.2 hz.2 z.1
  have hη' : ContDiffOn ℝ ∞ (η ∘ trans) Ω :=
    hη.comp ht.contDiffOn (fun _ hz => hz)
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × E => contraction v (η (trans z))) Ω := by
    exact (contraction (p := p) v).contDiff.comp_contDiffOn hη'
  have hWeight : ContDiffOn ℝ ∞ (fun z : ℝ × E => 1 - z.1) Ω :=
    (contDiff_const.sub contDiff_fst).contDiffOn
  have hF : ContDiffOn ℝ ∞ (integrand v η) Ω := hWeight.smul hG
  refine ⟨compact_parameter_integral_contDiffOn hΩ hU (integrand v η) hF hTube,?_⟩
  intro x hx
  have hDex := compact_parameter_integral_extDeriv hΩ hU (integrand v η) hF hTube hx
  change extDeriv (homotopy v η) x = _ at hDex
  rw [hDex]
  let A (t : ℝ) := η (x + t • v)
  let B (t : ℝ) := (1 - t) • fderiv ℝ η (x + t • v) v
  have hIntegrand (t : ℝ) :
      ContinuousAlternatingMap.alternatizeUncurryFin (parameterDerivative (integrand v η) (t,x)) = B t := by
    have hm : x + t • v ∈ U := hTrans x hx t
    rw [parameterDerivative_eq_fderiv_slice hΩ (integrand v η) hF (show (t,x) ∈ Ω from hm)]
    change extDeriv ((1-t) • (fun y => contraction v (η (y + t • v)))) x = B t
    rw [extDeriv_fun_smul]
    have hShift :
        extDeriv (fun y => contraction v (η (y + t • v))) x =
          extDeriv (fun y => contraction v (η y)) (x + t • v) := by
      unfold extDeriv
      exact congrArg (fun D : E →L[ℝ] (E [⋀^Fin p]→L[ℝ] F) =>
        ContinuousAlternatingMap.alternatizeUncurryFin D)
        (fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : E => contraction v (η y)) (x := x) (t • v))
    rw [hShift]
    have h := extDeriv_contraction ((hη.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)) v
    rw [hClosed hm, Pi.zero_apply, map_zero, add_zero] at h
    rw [h]
  simp_rw [hIntegrand]
  have hPath : Continuous (fun t : ℝ => x + t • v) := continuous_const.add
    (continuous_id.smul continuous_const)
  have hMaps : MapsTo (fun t : ℝ => x + t • v) univ U := fun t _ => hTrans x hx t
  have hA : Continuous A := continuousOn_univ.mp (hη.continuousOn.comp hPath.continuousOn hMaps)
  have hD : Continuous (fun t : ℝ => fderiv ℝ η (x + t • v) v) := by
    apply continuousOn_univ.mp
    exact ((hη.continuousOn_fderiv_of_isOpen hU (by simp)).comp hPath.continuousOn hMaps).clm_apply
      continuousOn_const
  have hB : Continuous B := (continuous_const.sub continuous_id).smul hD
  have hT (t : ℝ) : HasDerivAt (fun s => (1-s) • A s) (B t - A t) t := by
    have hP : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have hw := (hη.contDiffAt (hU.mem_nhds (hTrans x hx t))).differentiableAt (by simp)
    have hA' : HasDerivAt A (fderiv ℝ η (x + t • v) v) t :=
      hw.hasFDerivAt.comp_hasDerivAt t hP
    have hC := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul hA'
    change HasDerivAt (fun s => (1-s) • A s)
      ((1-t) • fderiv ℝ η (x + t • v) v + ((0 : ℝ) - 1) • A t) t at hC
    simpa only [zero_sub,sub_eq_add_neg,zero_add,neg_one_smul,B] using hC
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hT t) ((hB.sub hA).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hB.intervalIntegrable 0 1) (hA.intervalIntegrable 0 1)] at hFTC
  simp only [sub_self,zero_smul,sub_zero,one_smul,zero_smul,add_zero,A] at hFTC
  change (∫ t : ℝ in (0 : ℝ)..1, B t) = (∫ t : ℝ in (0 : ℝ)..1, A t) - η x
  exact (sub_eq_iff_eq_add.mp hFTC).trans (by abel)

#print axioms average_invariant
#print axioms closed_homotopy

end CodexAIGCSmoothTranslationAverage