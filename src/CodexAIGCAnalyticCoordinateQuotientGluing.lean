import CodexAIGCCoordinateProductDense
import CodexAIGCCoordinatePoleIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Filter
open scoped Topology
namespace CodexAIGC.AnalyticCoordinateQuotientGluing
open CoordinatePoleIdentity

theorem unique_value {d : ℕ} (S : Finset (Fin d)) (b g h : (Fin d → ℂ) → ℂ)
    (z : Fin d → ℂ) (hg : AnalyticAt ℂ g z) (hh : AnalyticAt ℂ h z)
    (hbg : ∀ᶠ w in 𝓝 z, b w = product S w * g w)
    (hbh : ∀ᶠ w in 𝓝 z, b w = product S w * h w) : g z = h z := by
  apply CoordinateProductDense.extend_equality S z hg.continuousAt hh.continuousAt
  filter_upwards [hbg,hbh] with w hwg hwh hn
  exact mul_left_cancel₀ hn (hwg.symm.trans hwh)

theorem glue {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) (hU : IsOpen U)
    (b : (Fin d → ℂ) → ℂ)
    (hloc : ∀ z ∈ U, ∃ g : (Fin d → ℂ) → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, b w = product S w * g w) :
    ∃ g : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ g U ∧
      ∀ z ∈ U, b z = product S z * g z := by
  classical
  let chosen (z : Fin d → ℂ) : (Fin d → ℂ) → ℂ :=
    if hz : z ∈ U then Classical.choose (hloc z hz) else 0
  have hc (z : Fin d → ℂ) (hz : z ∈ U) : AnalyticAt ℂ (chosen z) z ∧
      ∀ᶠ w in 𝓝 z, b w = product S w * chosen z w := by
    dsimp only [chosen]
    rw [dif_pos hz]
    exact Classical.choose_spec (hloc z hz)
  let g : (Fin d → ℂ) → ℂ := fun z => chosen z z
  refine ⟨g,?_,?_⟩
  · intro z hz
    apply (hc z hz).1.congr
    filter_upwards [hU.mem_nhds hz,(hc z hz).1.eventually_analyticAt,
      (hc z hz).2.eventually_nhds] with w hw hA hE
    exact unique_value S b (chosen z) (chosen w) w hA (hc w hw).1 hE (hc w hw).2
  · intro z hz
    exact (hc z hz).2.self_of_nhds

end CodexAIGC.AnalyticCoordinateQuotientGluing
