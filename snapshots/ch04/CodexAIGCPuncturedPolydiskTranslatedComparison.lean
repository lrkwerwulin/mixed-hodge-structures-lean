import CodexAIGCPuncturedPolydiskSmoothSurjectivity
import CodexAIGCPuncturedPolydiskExactness
import CodexAIGCPuncturedPolydiskRecenter

noncomputable section
set_option autoImplicit false

open Metric Set
open scoped ContDiff

namespace CodexAIGC.PuncturedPolydiskTranslatedComparison

open CoordinateDivisionCoefficients (E)
open PuncturedDiscDescent PuncturedPolydiskAxisFill PuncturedPolydiskRecenter

variable {d p : ℕ} (K : Finset (Fin (d+1))) (c : E (d+1)) {r : ℝ}

private abbrev CForm (q : ℕ) := E (d+1) [⋀^Fin q]→L[ℂ] ℂ
private abbrev RForm (q : ℕ) := E (d+1) [⋀^Fin q]→L[ℝ] ℂ
private abbrev model (r : ℝ) (K : Finset (Fin (d+1))) :=
  domain (fun _ => ball (0 : ℂ) r) r K

private theorem center_mem (hc : ∀ i ∈ K, c i = 0) {z : E (d+1)} (hz : z ∈ translated K c r) :
    z-c ∈ model r K := by
  apply (translated_iff K c hc r (z-c)).mp
  rwa [sub_add_cancel]

private theorem model_point {r : ℝ} (hr : 0 < r) :
    ((r/2 : ℝ) : ℂ) ∈ puncturedDisc r := by
  refine ⟨Complex.ofReal_ne_zero.mpr (by positivity),?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/2)]
  linarith

/-- Surjectivity on positive cohomology over the actual translated chart
neighborhood from the adapted polydisk construction. -/
theorem exists_holomorphic (hc : ∀ i ∈ K, c i = 0) (hr : 0 < r) (a : E (d+1) → RForm (d := d) (p+1))
    (ha : ContDiffOn ℝ ∞ a (translated K c r))
    (hD : EqOn (extDeriv a) 0 (translated K c r)) :
    ∃ (b : E (d+1) → CForm (d := d) (p+1)) (η : E (d+1) → RForm (d := d) p),
      AnalyticOnNhd ℂ b (translated K c r) ∧ EqOn (extDeriv b) 0 (translated K c r) ∧
      ContDiffOn ℝ ∞ η (translated K c r) ∧
      EqOn (extDeriv η) (fun z => a z - (b z).restrictScalars ℝ) (translated K c r) := by
  let a₀ (w : E (d+1)) := a (w+c)
  have hm : MapsTo (fun w : E (d+1) => w+c) (model r K) (translated K c r) :=
    fun w hw => (translated_iff K c hc r w).mpr hw
  have hS : ContDiff ℝ ∞ (fun w : E (d+1) => w+c) := contDiff_id.add contDiff_const
  have ha₀ : ContDiffOn ℝ ∞ a₀ (model r K) := ha.comp hS.contDiffOn hm
  have hD₀ : EqOn (extDeriv a₀) 0 (model r K) := by
    intro w hw
    rw [show extDeriv a₀ w = extDeriv a (w+c) from exterior_translate a c w]
    exact hD (hm hw)
  obtain ⟨b,η,hb,hbD,hη,hηD⟩ :=
    PuncturedPolydiskSmoothSurjectivity.exists_holomorphic K (fun _ => isOpen_ball)
      (fun _ _ => rfl) hr a₀ ha₀ hD₀
  refine ⟨fun z => b (z-c),fun z => η (z-c),?_,?_,?_,?_⟩
  · intro z hz
    have hT : AnalyticAt ℂ (fun y : E (d+1) => y-c) z := analyticAt_id.fun_sub analyticAt_const
    exact (hb (z-c) (center_mem K c hc hz)).comp (f := fun v => v-c) hT
  · intro z hz
    exact (exterior_translate b (-c) z).trans (hbD (center_mem K c hc hz))
  · have hT : ContDiff ℝ ∞ (fun z : E (d+1) => z-c) := contDiff_id.sub contDiff_const
    exact hη.comp hT.contDiffOn (fun _ hz => center_mem K c hc hz)
  · intro z hz
    have h := (exterior_translate η (-c) z).trans (hηD (center_mem K c hc hz))
    simpa only [sub_eq_add_neg, a₀, add_assoc, neg_add_cancel, add_zero] using h

/-- Injectivity on positive cohomology over the same actual neighborhood. -/
theorem holomorphic_of_smooth (hc : ∀ i ∈ K, c i = 0) (hr : 0 < r) (a : E (d+1) → CForm (d := d) (p+1))
    (ha : AnalyticOnNhd ℂ a (translated K c r))
    (hClosed : EqOn (extDeriv a) 0 (translated K c r))
    (η : E (d+1) → RForm (d := d) p)
    (hη : ∀ z ∈ translated K c r, ContDiffAt ℝ 1 η z)
    (hExact : ∀ z ∈ translated K c r, extDeriv η z = (a z).restrictScalars ℝ) :
    ∃ b : E (d+1) → CForm (d := d) p, AnalyticOnNhd ℂ b (translated K c r) ∧
      EqOn (extDeriv b) a (translated K c r) := by
  let a₀ (w : E (d+1)) := a (w+c)
  let η₀ (w : E (d+1)) := η (w+c)
  have hm : MapsTo (fun w : E (d+1) => w+c) (model r K) (translated K c r) :=
    fun w hw => (translated_iff K c hc r w).mpr hw
  have ha₀ : AnalyticOnNhd ℂ a₀ (model r K) := by
    intro w hw
    have hT : AnalyticAt ℂ (fun v : E (d+1) => v+c) w := analyticAt_id.fun_add analyticAt_const
    exact (ha (w+c) (hm hw)).comp (f := fun v => v+c) hT
  have hC₀ : EqOn (extDeriv a₀) 0 (model r K) :=
    fun w hw => (exterior_translate a c w).trans (hClosed (hm hw))
  have hη₀ (w : E (d+1)) (hw : w ∈ model r K) : ContDiffAt ℝ 1 η₀ w := by
    have hT : ContDiffAt ℝ 1 (fun v : E (d+1) => v+c) w := contDiffAt_id.add contDiffAt_const
    exact (hη (w+c) (hm hw)).comp w hT
  have hE₀ (w : E (d+1)) (hw : w ∈ model r K) :
      extDeriv η₀ w = (a₀ w).restrictScalars ℝ :=
    (exterior_translate η c w).trans (hExact _ (hm hw))
  obtain ⟨b,hb,hbD⟩ := PuncturedPolydiskExactness.holomorphic_of_smooth
    (fun _ => ball (0 : ℂ) r) (fun _ => isOpen_ball) hr (model_point hr) K (fun _ _ => rfl)
    a₀ ha₀ hC₀ η₀ hη₀ hE₀
  refine ⟨fun z => b (z-c),?_,?_⟩
  · intro z hz
    have hT : AnalyticAt ℂ (fun y : E (d+1) => y-c) z := analyticAt_id.fun_sub analyticAt_const
    exact (hb (z-c) (center_mem K c hc hz)).comp (f := fun v => v-c) hT
  · intro z hz
    have h := (exterior_translate b (-c) z).trans (hbD (center_mem K c hc hz))
    simpa only [sub_eq_add_neg, a₀, add_assoc, neg_add_cancel, add_zero] using h

#print axioms exists_holomorphic
#print axioms holomorphic_of_smooth

end CodexAIGC.PuncturedPolydiskTranslatedComparison
