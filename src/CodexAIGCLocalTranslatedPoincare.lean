import CodexAIGCLocalRadialPoincare
import CodexAIGCLocalPullbackLaws
import Mathlib.Analysis.Normed.Module.Convex

/-! Genuine positive-degree Poincare on domains
star-shaped about any center, using actual translation pullback chain maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
open Set Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem formOn_starConvex_poincare {U : Set E} (hU : IsOpen U) (a : E)
    (hstar : StarConvex ℝ a U) (n : ℕ) (α : FormOn E U (n + 1))
    (hclosed : exteriorDerivativeOn hU.uniqueDiffOn (n + 1) α = 0) :
    ∃ β : FormOn E U n, exteriorDerivativeOn hU.uniqueDiffOn n β = α := by
  let V : Set E := (fun y : E => a + y) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hsV : StarConvex ℝ (0 : E) V := by
    exact (show StarConvex ℝ (a + 0) U by simpa only [add_zero] using hstar).preimage_add_right
  let g : E → E := fun y => a + y
  let f : E → E := fun x => x - a
  have hg : ContDiffOn ℝ ∞ g V := contDiffOn_const.add contDiffOn_id
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_id.sub contDiffOn_const
  have hVU : MapsTo g V U := fun _ hy => hy
  have hUV : MapsTo f U V := by
    intro x hx
    change a + (x - a) ∈ U
    have he : a + (x - a) = x := by abel
    rw [he]
    exact hx
  let front (m : ℕ) := pullbackOn hV.uniqueDiffOn g hg hVU m
  let back (m : ℕ) := pullbackOn hU.uniqueDiffOn f hf hUV m
  have hfront : exteriorDerivativeOn hV.uniqueDiffOn (n + 1) (front (n + 1) α) = 0 := by
    have h := congrArg (fun L => L α)
      (exteriorDerivativeOn_comp_pullbackOn hV hU.uniqueDiffOn g hg hVU (n + 1))
    simpa only [front, LinearMap.comp_apply, hclosed, map_zero] using h
  obtain ⟨b, hb⟩ := formOn_radial_poincare hV hsV n (front (n + 1) α) hfront
  have hback : back (n + 1) (front (n + 1) α) = α := by
    have hc := congrArg (fun L => L α)
      (pullbackOn_comp hU.uniqueDiffOn hV.uniqueDiffOn f hf hUV g hg hVU (n + 1))
    have hgf : g ∘ f = id := by
      funext x
      change a + (x - a) = x
      abel
    simp only [hgf] at hc
    simpa only [back, front, pullbackOn_id, LinearMap.comp_apply, LinearMap.id_apply] using hc.symm
  refine ⟨back n b, ?_⟩
  have h := congrArg (fun L => L b)
    (exteriorDerivativeOn_comp_pullbackOn hU hV.uniqueDiffOn f hf hUV n)
  exact (show exteriorDerivativeOn hU.uniqueDiffOn n (back n b) =
    back (n + 1) (exteriorDerivativeOn hV.uniqueDiffOn n b) from h).trans
      (by rw [hb]; exact hback)

/-- Small open balls have actual positive-degree primitives. -/
theorem formOn_ball_poincare (a : E) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (α : FormOn E (ball a r) (n + 1))
    (hclosed : exteriorDerivativeOn isOpen_ball.uniqueDiffOn (n + 1) α = 0) :
    ∃ β : FormOn E (ball a r) n,
      exteriorDerivativeOn isOpen_ball.uniqueDiffOn n β = α :=
  formOn_starConvex_poincare isOpen_ball a
    ((convex_ball a r).starConvex (mem_ball_self hr)) n α hclosed

end CodexAIGC.MixedHodge.LocalDifferentialForms



