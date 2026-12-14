import CodexAIGCCoordinateHyperplaneDense
import CodexAIGCAnalyticCoordinateDivision

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open Filter
namespace CodexAIGC.AnalyticCoordinateProductDivision
open AlternatingCoordinateExpansion

theorem divide_one {d : ℕ} (i : Fin d) (x : E d) {f : E d → ℂ}
    (hf : AnalyticAt ℂ f x) (hz : ∀ᶠ z in 𝓝 x, z i = 0 → f z = 0) :
    ∃ g : E d → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ z in 𝓝 x, f z = z i * g z := by
  by_cases hi : x i = 0
  · exact AnalyticCoordinateDivision.on_coordinate_hyperplane i x hi hf hz
  have ha : AnalyticAt ℂ (fun z : E d => z i) x :=
    (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt x
  refine ⟨fun z => (z i)⁻¹ * f z,(ha.inv hi).mul hf,?_⟩
  filter_upwards [ha.continuousAt.eventually_ne hi] with z hz
  rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]

theorem preserves_vanishing {d : ℕ} (i j : Fin d) (hij : i ≠ j) (x : E d)
    {f g : E d → ℂ} (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, f z = z i * g z)
    (hz : ∀ᶠ z in 𝓝 x, z j = 0 → f z = 0) :
    ∀ᶠ z in 𝓝 x, z j = 0 → g z = 0 := by
  filter_upwards [hg.eventually_continuousAt,he.eventually_nhds,hz.eventually_nhds]
    with y hgy hey hzy hy
  apply CoordinateHyperplaneDense.extend_zero j y hy hgy
  filter_upwards [hey,hzy] with z hez hzz hzj hgood
  have hzi : z i ≠ 0 := hgood i hij
  have hzero : z i * g z = 0 := hez.symm.trans (hzz hzj)
  exact (mul_eq_zero.mp hzero).resolve_left hzi

theorem product {d : ℕ} (S : Finset (Fin d)) (x : E d) {f : E d → ℂ}
    (hf : AnalyticAt ℂ f x)
    (hz : ∀ i ∈ S, ∀ᶠ z in 𝓝 x, z i = 0 → f z = 0) :
    ∃ g : E d → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, f z = (∏ i ∈ S, z i) * g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f,hf,?_⟩
    exact Filter.Eventually.of_forall (fun z => by simp)
  | @insert i S hi ih =>
    obtain ⟨g,hg,hfg⟩ := divide_one i x hf (hz i (Finset.mem_insert_self i S))
    have hzg : ∀ j ∈ S, ∀ᶠ z in 𝓝 x, z j = 0 → g z = 0 := by
      intro j hj
      have hij : i ≠ j := by intro h; exact hi (h.symm ▸ hj)
      exact preserves_vanishing i j hij x hg hfg
        (hz j (Finset.mem_insert_of_mem hj))
    obtain ⟨h,hh,hgh⟩ := ih hg hzg
    refine ⟨h,hh,?_⟩
    filter_upwards [hfg,hgh] with z hfz hgz
    rw [hfz,hgz,Finset.prod_insert hi,mul_assoc]

end CodexAIGC.AnalyticCoordinateProductDivision
