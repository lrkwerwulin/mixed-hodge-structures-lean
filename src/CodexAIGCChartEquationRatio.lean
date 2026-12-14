import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCOpenAnalyticAtlas
import CodexAIGCAnalyticCoordinateRatio

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.ChartEquationRatio
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
  (e f : Chart X) (ia : A → Fin X.dimension) (ib : B → Fin X.dimension)
  (la : A ↪ J) (lb : B ↪ J) (D : J → Set X.space)

theorem component_analytic (z : Coordinates X)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source) (b : B) :
    AnalyticAt ℂ (fun w => f.val (e.val.symm w) (ib b)) z := by
  have h := X.analytic_transition e.val e.property f.val f.property z hz
  exact ((ContinuousLinearMap.proj (ib b) : Coordinates X →L[ℂ] ℂ).analyticAt _).comp h

theorem component_derivative_surjective (z : Coordinates X)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source) (b : B) :
    Function.Surjective (fderiv ℂ (fun w => f.val (e.val.symm w) (ib b)) z) := by
  have ha := X.analytic_transition e.val e.property f.val f.property z hz
  have hs := (OpenAnalyticAtlas.chart_transition_bijective X e f z hz).2
  intro c
  obtain ⟨v,hv⟩ := hs (Pi.single (ib b) c)
  refine ⟨v,?_⟩
  rw [fderiv_apply ha.differentiableAt (ib b)]
  change fderiv ℂ (fun w => f.val (e.val.symm w)) z v (ib b) = c
  rw [hv]
  simp

theorem labelled_analytic (z : Coordinates X)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source) (j : J) :
    AnalyticAt ℂ (fun w => LabelledFiniteProducts.factor lb
      (fun b => f.val (e.val.symm w) (ib b)) j) z :=
  LabelledFiniteProducts.analytic_factor lb _ z (component_analytic e f ib z hz) j

theorem labelled_derivative_surjective (z : Coordinates X)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source) (j : J)
    (hj : LabelledFiniteProducts.factor lb (fun b => f.val (e.val.symm z) (ib b)) j = 0) :
    Function.Surjective (fderiv ℂ (fun w => LabelledFiniteProducts.factor lb
      (fun b => f.val (e.val.symm w) (ib b)) j) z) := by
  by_cases h : ∃ b, lb b = j
  · obtain ⟨b,rfl⟩ := h
    have he : (fun w => LabelledFiniteProducts.factor lb
        (fun b => f.val (e.val.symm w) (ib b)) (lb b)) =
        (fun w : Coordinates X => f.val (e.val.symm w) (ib b)) := by
      funext w
      exact LabelledFiniteProducts.factor_at lb _ b
    rw [he]
    exact component_derivative_surjective e f ib z hz b
  · rw [LabelledFiniteProducts.factor_off lb _ j h] at hj
    exact (one_ne_zero hj).elim

theorem exists_ratio (x : X.space) (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (ha : ∀ j y, y ∈ e.val.source →
      (y ∈ D j ↔ ∃ a, la a = j ∧ e.val y (ia a) = 0))
    (hb : ∀ j y, y ∈ f.val.source →
      (y ∈ D j ↔ ∃ b, lb b = j ∧ f.val y (ib b) = 0)) :
    ∃ q : Coordinates X → ℂ, AnalyticAt ℂ q (e.val x) ∧ q (e.val x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e.val x), (∏ a, z (ia a)) = q z * ∏ b, f.val (e.val.symm z) (ib b) := by
  let z0 := e.val x
  have hz0 : z0 ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source := by
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val x) ∈ f.val.source
    rw [e.val.left_inv he]
    exact hf
  have ho : IsOpen (e.val.target ∩ e.val.symm ⁻¹' f.val.source) :=
    e.val.isOpen_inter_preimage_symm f.val.open_source
  have hz (j : J) : ∀ᶠ z in 𝓝 z0,
      LabelledFiniteProducts.factor la (fun a => z (ia a)) j = 0 ↔
      LabelledFiniteProducts.factor lb (fun b => f.val (e.val.symm z) (ib b)) j = 0 := by
    filter_upwards [ho.mem_nhds hz0] with z hzw
    have hey : e.val.symm z ∈ e.val.source := e.val.map_target hzw.1
    have hfy : e.val.symm z ∈ f.val.source := hzw.2
    have hae : ∀ j, e.val.symm z ∈ D j ↔ ∃ a, la a = j ∧ z (ia a) = 0 := by
      intro j
      simpa only [e.val.right_inv hzw.1] using ha j (e.val.symm z) hey
    exact (LabelledFiniteProducts.zero_iff la _ _ hae j).trans
      (LabelledFiniteProducts.zero_iff lb _ _ (fun j => hb j (e.val.symm z) hfy) j).symm
  obtain ⟨q,hq,hqn,hqe⟩ := AnalyticCoordinateRatio.labelled ia la
    (fun j w => LabelledFiniteProducts.factor lb
      (fun b => f.val (e.val.symm w) (ib b)) j) z0
    (labelled_analytic e f ib lb z0 hz0) hz
    (labelled_derivative_surjective e f ib lb z0 hz0)
  refine ⟨q,hq,hqn,?_⟩
  simpa only [LabelledFiniteProducts.product] using hqe

end CodexAIGC.ChartEquationRatio
