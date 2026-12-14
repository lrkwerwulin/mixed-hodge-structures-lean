import CodexAIGCCoordinateDivisionSum
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology ENNReal
open Filter
namespace CodexAIGC.AnalyticCoordinateDivision
open CoordinateDivisionCoefficients CoordinateDivisionRadius CoordinateDivisionSum
variable {d : ℕ} (i : Fin d)

theorem at_zero {f : E d → ℂ} (hf : AnalyticAt ℂ f 0)
    (hv : ∀ᶠ z in 𝓝 (0 : E d), z i = 0 → f z = 0) :
    ∃ g : E d → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : E d), f z = z i * g z := by
  obtain ⟨p,r,hp⟩ := hf
  have hpp : 0 < p.radius := hp.r_pos.trans_le hp.r_le
  let g : E d → ℂ := (series i p).sum
  have hga : AnalyticAt ℂ g 0 :=
    analytic i p 0 (by simpa only [Metric.mem_eball,edist_self] using hpp)
  refine ⟨g,hga,?_⟩
  have hproj : Tendsto (project i) (𝓝 (0 : E d)) (𝓝 (0 : E d)) := by
    simpa only [map_zero] using (project i).continuous.continuousAt.tendsto (x := (0 : E d))
  have hpv : ∀ᶠ z in 𝓝 (0 : E d), f (project i z) = 0 := by
    filter_upwards [hproj.eventually hv] with z hz
    apply hz
    simp [project_apply]
  filter_upwards [Metric.eball_mem_nhds (0 : E d) hp.r_pos,hpv] with z hz hzv
  have hz' : z ∈ Metric.eball (0 : E d) p.radius :=
    Metric.eball_subset_eball hp.r_le hz
  have h1 : f z = p.sum z := by simpa only [zero_add] using hp.sum hz
  have h2 : f (project i z) = p.sum (project i z) := by
    simpa only [zero_add] using hp.sum (project_mem_eball i z hz)
  have h := sum_difference i p z hz'
  rw [← h1,← h2,hzv,sub_zero] at h
  exact h

theorem at_point {f : E d → ℂ} (x : E d) (hf : AnalyticAt ℂ f x)
    (hv : ∀ᶠ z in 𝓝 x, z i = x i → f z = 0) :
    ∃ g : E d → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, f z = (z i - x i) * g z := by
  have ht : AnalyticAt ℂ (fun z : E d => f (x + z)) 0 := by
    apply AnalyticAt.comp_of_eq hf (analyticAt_const.add analyticAt_id)
    exact add_zero x
  have htv : ∀ᶠ z in 𝓝 (0 : E d), z i = 0 → f (x+z) = 0 := by
    have hcont : Tendsto (fun z : E d => x+z) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun z : E d => x+z) := continuous_const.add continuous_id
      simpa only [add_zero] using hc.continuousAt.tendsto (x := (0 : E d))
    filter_upwards [hcont.eventually hv] with z hz hzi
    exact hz (by simp only [Pi.add_apply,hzi,add_zero])
  obtain ⟨g,hg,he⟩ := at_zero i ht htv
  refine ⟨fun z => g (z-x),?_,?_⟩
  · simpa only [zero_add] using hg.comp_sub x
  · have hcont : Tendsto (fun z : E d => z-x) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun z : E d => z-x) := continuous_id.sub continuous_const
      simpa only [sub_self] using hc.continuousAt.tendsto (x := x)
    filter_upwards [hcont.eventually he] with z hz
    simpa only [add_sub_cancel,Pi.sub_apply] using hz

theorem on_coordinate_hyperplane {f : E d → ℂ} (x : E d) (hxi : x i = 0)
    (hf : AnalyticAt ℂ f x) (hv : ∀ᶠ z in 𝓝 x, z i = 0 → f z = 0) :
    ∃ g : E d → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, f z = z i * g z := by
  have hv' : ∀ᶠ z in 𝓝 x, z i = x i → f z = 0 := by simpa only [hxi] using hv
  obtain ⟨g,hg,he⟩ := at_point i x hf hv'
  exact ⟨g,hg,by simpa only [hxi,sub_zero] using he⟩

end CodexAIGC.AnalyticCoordinateDivision
