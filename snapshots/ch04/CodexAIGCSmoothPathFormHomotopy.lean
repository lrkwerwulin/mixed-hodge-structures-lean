import CodexAIGCConstantVectorFormContraction
import CodexAIGCCompactParameterIntegralSmoothness
import CodexAIGCRadialExteriorIntegralExchange
import CodexAIGCRadialSpatialDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ContDiff Interval

namespace CodexAIGC.SmoothPathFormHomotopy

open CodexAIGC.ConstantVectorFormContraction
open CodexAIGC.MixedHodge.RadialForms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {p : ℕ}

def spatial (q : ℕ) :
    ((ℝ × E) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)

def primitive (β : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] ℂ) (x : E) :
    E [⋀^Fin p]→L[ℝ] ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, spatial p (contraction (1,0) (β (t,x)))

private theorem slice_extDeriv {α : ℝ × E → (ℝ × E) [⋀^Fin p]→L[ℝ] ℂ}
    {t : ℝ} {x : E} (hα : DifferentiableAt ℝ α (t,x)) :
    extDeriv (fun y => spatial p (α (t,y))) x = spatial (p+1) (extDeriv α (t,x)) := by
  let k (y : E) := (t,y)
  have hk : ContDiff ℝ 2 k := contDiff_const.prodMk contDiff_id
  have hkD (y : E) : fderiv ℝ k y = ContinuousLinearMap.inr ℝ ℝ E :=
    (hasFDerivAt_prodMk_right t y).fderiv
  have hd := extDeriv_pullback (f := k) (x := x) hα hk.contDiffAt (show minSmoothness ℝ 2 ≤ 2 by simp)
  simp_rw [hkD] at hd
  exact hd

set_option maxHeartbeats 2000000 in
/-- A smooth closed form on a neighborhood of a product with a time interval
has cohomologous restrictions at the two endpoints. -/
theorem closed_homotopy {U : Set E} {Ω : Set (ℝ × E)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hTube : Icc (0 : ℝ) 1 ×ˢ U ⊆ Ω)
    (β : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] ℂ)
    (hβ : ContDiffOn ℝ ∞ β Ω) (hClosed : EqOn (extDeriv β) 0 Ω) :
    ContDiffOn ℝ ∞ (primitive β) U ∧
      EqOn (extDeriv (primitive β))
        (fun x => spatial (p+1) (β (1,x)) - spatial (p+1) (β (0,x))) U := by
  let C := contraction (F := ℂ) (p := p) ((1,0) : ℝ × E)
  let f (z : ℝ × E) := spatial p (C (β z))
  have hF : ContDiffOn ℝ ∞ f Ω := ((spatial p).comp C).contDiff.comp_contDiffOn hβ
  refine ⟨compact_parameter_integral_contDiffOn hΩ hU f hF hTube,?_⟩
  intro x hx
  let d (t : ℝ) := spatial (p+1) (fderiv ℝ β (t,x) ((1,0) : ℝ × E))
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousAlternatingMap.alternatizeUncurryFin (parameterDerivative f (t,x)) = d t := by
    have hz : (t,x) ∈ Ω := hTube ⟨ht,hx⟩
    rw [parameterDerivative_eq_fderiv_slice hΩ f hF hz]
    have hb := (hβ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have hC : DifferentiableAt ℝ (fun z => C (β z)) (t,x) :=
      C.differentiableAt.comp _ hb
    change extDeriv (fun y => spatial p (C (β (t,y)))) x = d t
    rw [slice_extDeriv hC]
    have h := extDeriv_contraction hb ((1,0) : ℝ × E)
    rw [hClosed hz, Pi.zero_apply, map_zero, add_zero] at h
    apply congrArg (spatial (p+1))
    exact h
  let g (t : ℝ) := spatial (p+1) (β (t,x))
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d t) t := by
    have hPath : HasDerivAt (fun s : ℝ => (s,x)) ((1,0) : ℝ × E) t := by
      exact (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
    have htx : (t,x) ∈ Ω := hTube ⟨ht,hx⟩
    have hB := (hβ.contDiffAt (hΩ.mem_nhds htx)).differentiableAt (by simp)
    have hb : HasDerivAt (fun s : ℝ => β (s,x)) (fderiv ℝ β (t,x) ((1,0) : ℝ × E)) t :=
      hB.hasFDerivAt.comp_hasDerivAt t hPath
    exact (spatial (p+1)).hasFDerivAt.comp_hasDerivAt t hb
  have hD : ContinuousOn d (Icc (0 : ℝ) 1) := by
    have hPath : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
    have hMaps : MapsTo (fun t : ℝ => (t,x)) (Icc (0 : ℝ) 1) Ω :=
      fun t ht => hTube (show (t,x) ∈ Icc (0 : ℝ) 1 ×ˢ U from ⟨ht,hx⟩)
    have hβd := (hβ.continuousOn_fderiv_of_isOpen hΩ (by simp)).comp hPath.continuousOn hMaps
    exact (spatial (E := E) (p+1)).continuous.comp_continuousOn
      (hβd.clm_apply (continuousOn_const (c := ((1,0) : ℝ × E))))
  have hOrdered : (0 : ℝ) ≤ 1 := by norm_num
  have hI : IntervalIntegrable d volume 0 1 := ContinuousOn.intervalIntegrable
    (by rwa [uIcc_of_le hOrdered])
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht => hg t (by simpa only [uIcc_of_le hOrdered] using ht)) hI
  calc
    extDeriv (primitive β) x =
        ∫ t : ℝ in (0 : ℝ)..1,
          ContinuousAlternatingMap.alternatizeUncurryFin (parameterDerivative f (t,x)) :=
      compact_parameter_integral_extDeriv hΩ hU f hF hTube hx
    _ = ∫ t : ℝ in (0 : ℝ)..1, d t :=
      intervalIntegral.integral_congr (fun t ht => hd t (by simpa only [uIcc_of_le hOrdered] using ht))
    _ = _ := he

#print axioms closed_homotopy

end CodexAIGC.SmoothPathFormHomotopy
