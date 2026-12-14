import CodexAIGCHolomorphicChartOperations
import Mathlib.Order.Filter.Finite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open Filter TopologicalSpace
namespace CodexAIGC.HolomorphicFiniteCoefficients
open MixedHodge.PetersSteenbrink.Ch04

/-- Realize a finite family of analytic coefficient germs as actual holomorphic
zero-form sections on one chart neighborhood, retaining any given eventual identity. -/
theorem realize {X : AnalyticManifold} (V : Opens X.space) (x : X.space) (hx : x ∈ V)
    (e : Chart X) (he : x ∈ e.val.source) {I : Type} [Finite I]
    (f : I → Coordinates X → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) (e.val x))
    (P : Coordinates X → Prop) (hP : ∀ᶠ z in 𝓝 (e.val x), P z) :
    ∃ O : Opens X.space, ∃ _hO : O ≤ V,
      x ∈ O ∧ (O : Set X.space) ⊆ e.val.source ∧
      (∀ z ∈ chartDomain X O e, P z) ∧
      ∃ coeff : I → HolomorphicForm X O 0,
        ∀ i z, z ∈ chartDomain X O e →
          (coeff i).val e z (fun j : Fin 0 => Fin.elim0 j) = f i z := by
  have hA : ∀ᶠ z in 𝓝 (e.val x), ∀ i, AnalyticAt ℂ (f i) z :=
    Filter.eventually_all.mpr (fun i => (hf i).eventually_analyticAt)
  obtain ⟨U,hUP,hU,hxU⟩ := mem_nhds_iff.mp (hP.and hA)
  let O : Opens X.space := V ⊓ ⟨e.val.source ∩ e.val ⁻¹' U,e.val.isOpen_inter_preimage hU⟩
  have hOV : O ≤ V := inf_le_left
  have hOx : x ∈ O := ⟨hx,he,hxU⟩
  have hOS : (O : Set X.space) ⊆ e.val.source := fun y hy => hy.2.1
  have hcoord : ∀ z ∈ chartDomain X O e, z ∈ U := by
    intro z hz
    have hOz : e.val.symm z ∈ O := interior_subset hz.2
    simpa only [Set.mem_preimage,e.val.right_inv hz.1] using hOz.2.2
  have han : ∀ i y, y ∈ interior (O : Set X.space) → AnalyticAt ℂ (f i) (e.val y) := by
    intro i y hy
    have hOy : y ∈ O := interior_subset hy
    exact (hUP hOy.2.2).2 i
  refine ⟨O,hOV,hOx,hOS,(fun z hz => (hUP (hcoord z hz)).1),
    (fun i => HolomorphicChartOperations.scalar e hOS (f i) (han i)),?_⟩
  intro i z hz
  rw [HolomorphicChartOperations.scalar_formula e hOS (f i) (han i) z hz]
  rfl

end CodexAIGC.HolomorphicFiniteCoefficients
