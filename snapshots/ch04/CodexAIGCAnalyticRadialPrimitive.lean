import CodexAIGCAnalyticRadialAverage
import CodexAIGCRadialHomotopyFormula
import CodexAIGCExteriorDerivativeRestrictScalars

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped ContDiff ENNReal Interval Topology

namespace CodexAIGC.AnalyticRadialPrimitive

open MixedHodge.RadialForms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℂ] ℂ

def insertion (n : ℕ) : Form (E := E) (n+1) →L[ℂ] E →L[ℂ] Form (E := E) n :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℂ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap

def primitive {n : ℕ} (a : E → Form (E := E) (n+1)) (z : E) : Form (E := E) n :=
  insertion (E := E) n (AnalyticRadialAverage.average n a z) z

theorem analyticOnNhd {n : ℕ} {a : E → Form (E := E) (n+1)}
    {p : FormalMultilinearSeries ℂ E (Form (E := E) (n+1))} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall a p 0 r) :
    AnalyticOnNhd ℂ (primitive a) (eball (0 : E) r) := by
  have hav := (AnalyticRadialAverage.hasFPowerSeriesOnBall hp n).analyticOnNhd
  intro z hz
  let eval : (E →L[ℂ] Form (E := E) n) →L[ℂ] E →L[ℂ] Form (E := E) n :=
    (ContinuousLinearMap.apply ℂ (Form (E := E) n)).flip
  have hL : AnalyticAt ℂ (fun v : Form (E := E) (n+1) => insertion (E := E) n v)
      (AnalyticRadialAverage.average n a z) :=
    @ContinuousLinearMap.analyticAt ℂ _ (Form (E := E) (n+1)) _ _
      (E →L[ℂ] Form (E := E) n) _ _ (insertion (E := E) n) _
  have hins := hL.comp (hav z hz)
  exact (eval.analyticAt_bilinear _).comp₂ hins analyticAt_id

private def reduce {n : ℕ} :
    Form (E := E) n →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap

theorem restrict_primitive {U : Set E} (hstar : StarConvex ℝ 0 U)
    {n : ℕ} {a : E → Form (E := E) (n+1)} (ha : ContinuousOn a U)
    {x : E} (hx : x ∈ U) :
    (primitive a x).restrictScalars ℝ =
      radialHomotopy (fun z => (a z).restrictScalars ℝ) x := by
  let f (t : ℝ) := t ^ n • a ((t : ℂ) • x)
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) • x ∈ U := by
    change algebraMap ℝ ℂ t • x ∈ U
    rw [algebraMap_smul]
    exact hstar.smul_mem hx ht.1 ht.2
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    have hc : Continuous (fun t : ℝ => (t : ℂ) • x) :=
      Complex.continuous_ofReal.smul continuous_const
    exact (continuous_id.pow n).continuousOn.smul (ha.comp hc.continuousOn fun _ ht => hmem ht)
  have hi : IntervalIntegrable f volume 0 1 :=
    (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hcont :
      ContinuousOn f (uIcc (0 : ℝ) 1)).intervalIntegrable
  let L := (reduce (E := E) (n := n)).comp (((insertion (E := E) n).flip x).restrictScalars ℝ)
  change L (∫ t : ℝ in (0 : ℝ)..1, f t) = _
  rw [← L.intervalIntegral_comp_comm hi]
  unfold radialHomotopy
  apply intervalIntegral.integral_congr
  intro t _
  change L (t ^ n • a ((t : ℂ) • x)) =
    t ^ n • ((a (t • x)).restrictScalars ℝ).curryLeft x
  rw [show (t : ℂ) • x = t • x from algebraMap_smul ℂ t x]
  rw [map_smul]
  rfl

variable [FiniteDimensional ℝ E]

/-- The analytic primitive on a sufficiently small ball obtained by radial contraction. -/
theorem closed_at_origin {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    {n : ℕ} (a : E → Form (E := E) (n+1)) (ha : AnalyticAt ℂ a 0)
    (hclosed : ∀ x ∈ U, extDeriv a x = 0) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ U ∧
      AnalyticOnNhd ℂ (primitive a) W ∧ ∀ x ∈ W, extDeriv (primitive a) x = a x := by
  obtain ⟨p, r, hp⟩ := ha
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU 0 h0
  let W : Set E := eball (0 : E) r ∩ ball (0 : E) δ
  have hW : IsOpen W := isOpen_eball.inter isOpen_ball
  have hW0 : (0 : E) ∈ W := ⟨mem_eball_self hp.r_pos, mem_ball_self hδ⟩
  have hWU : W ⊆ U := fun _ hx => hsub hx.2
  have hs : StarConvex ℝ (0 : E) W :=
    ((convex_eball (0 : E) r).inter (convex_ball (0 : E) δ)).starConvex hW0
  have hA : AnalyticOnNhd ℂ a W := hp.analyticOnNhd.mono inter_subset_left
  have hP : AnalyticOnNhd ℂ (primitive a) W := (analyticOnNhd hp).mono inter_subset_left
  have hAR : ContDiffOn ℝ ∞ (fun z => (a z).restrictScalars ℝ) W := by
    have haR : AnalyticOnNhd ℝ a W := fun z hz => (hA z hz).restrictScalars
    exact (reduce (E := E) (n := n+1)).contDiff.comp_contDiffOn haR.contDiffOn_of_completeSpace
  have hzero (x : E) (hx : x ∈ W) :
      extDeriv (fun z => (a z).restrictScalars ℝ) x = 0 := by
    rw [ExteriorDerivativeRestrictScalars.derivative _ _ (hA x hx).differentiableAt,
      hclosed x (hWU hx)]
    rfl
  refine ⟨W, hW, hW0, hWU, hP, ?_⟩
  intro x hx
  have hR := radialHomotopy_closed hW hs _ hAR hzero hx
  have he : (fun z => (primitive a z).restrictScalars ℝ) =ᶠ[nhds x]
      radialHomotopy (fun z => (a z).restrictScalars ℝ) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact restrict_primitive hs hA.continuousOn hy
  rw [← he.extDeriv_eq,
    ExteriorDerivativeRestrictScalars.derivative _ _ (hP x hx).differentiableAt] at hR
  exact (ContinuousAlternatingMap.restrictScalarsLI ℝ).injective hR

end CodexAIGC.AnalyticRadialPrimitive

#print axioms CodexAIGC.AnalyticRadialPrimitive.closed_at_origin
