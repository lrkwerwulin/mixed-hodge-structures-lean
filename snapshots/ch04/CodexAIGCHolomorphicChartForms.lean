import CodexAIGCHolomorphicPullbackCoordinates
import CodexAIGCChartDomainFromOpen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.HolomorphicChartForms

open MixedHodge.PetersSteenbrink.Ch04 ChartDomainFromOpen

private theorem identity_holomorphic (X : AnalyticManifold) :
    IsHolomorphicMap X X (𝟙 X.space) := by
  intro e f z hz
  exact X.analytic_transition e.val e.property f.val f.property z hz

variable {X : AnalyticManifold} (e : Chart X) (U : Opens X.space)
  (hU : (U : Set X.space) ⊆ e.val.source) {p : ℕ}
  (B : Coordinates X → Alt X p)

private def raw (f : Chart X) (z : Coordinates X) : Alt X p :=
  if z ∈ chartDomain X U f then
    (B (e.val (f.val.symm z))).compContinuousLinearMap
      (fderiv ℂ (fun w => e.val (f.val.symm w)) z)
  else 0

private theorem raw_at (f : Chart X) (y : U) (hf : y.val ∈ f.val.source) :
    raw e U B f (f.val y.val) =
      (B (e.val y.val)).compContinuousLinearMap
        (fderiv ℂ (fun w => e.val (f.val.symm w)) (f.val y.val)) := by
  rw [raw, if_pos (coordinate_mem f U y hf), f.val.left_inv hf]

include hU in
private theorem compatible : FormCompatible X U p (raw e U B) := by
  constructor
  · intro f z hz
    exact if_neg hz
  · intro f g y hy hf hg v
    let yU : U := ⟨y, interior_subset hy⟩
    rw [raw_at e U B f yU hf, raw_at e U B g yU hg]
    have he := hU yU.property
    have hd := HolomorphicPullbackCoordinates.source_derivative
      (𝟙 X.space) (identity_holomorphic X) f g e y hf hg he
    change fderiv ℂ (fun w => e.val (f.val.symm w)) (f.val y) =
      (fderiv ℂ (fun w => e.val (g.val.symm w)) (g.val y)).comp
        (fderiv ℂ (fun w => g.val (f.val.symm w)) (f.val y)) at hd
    change B (e.val y) (fun i => fderiv ℂ (fun w => e.val (f.val.symm w)) (f.val y) (v i)) =
      B (e.val y) (fun i => fderiv ℂ (fun w => e.val (g.val.symm w)) (g.val y)
        (fderiv ℂ (fun w => g.val (f.val.symm w)) (f.val y) (v i)))
    rw [hd]
    rfl

include hU in
private theorem analytic (hB : AnalyticOnNhd ℂ B (chartDomain X U e))
    (f : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X U f) :
    AnalyticAt ℂ (raw e U B f) z := by
  let y : U := ⟨f.val.symm z, interior_subset hz.2⟩
  let φ : Coordinates X → Coordinates X := fun w => e.val (f.val.symm w)
  have hy := hU y.property
  have hφ : AnalyticAt ℂ φ z :=
    X.analytic_transition f.val f.property e.val e.property z ⟨hz.1, hy⟩
  have hBe : AnalyticAt ℂ B (φ z) := hB _ (coordinate_mem e U y hy)
  have hbe : AnalyticAt ℂ (fun w => B (φ w)) z :=
    AnalyticAt.comp (g := B) (f := φ) hBe hφ
  have h := AnalyticAlternatingPullback.analyticAt p hbe hφ.fderiv
  apply h.congr
  filter_upwards [(f.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
  exact (if_pos hw).symm

/-- Realize holomorphic alternating coefficients on an open subset
contained in a chart as a holomorphic form. -/
def form (hB : AnalyticOnNhd ℂ B (chartDomain X U e)) : HolomorphicForm X U p :=
  ⟨raw e U B, compatible e U hU B, fun f z hz => analytic e U hU B hB f z hz⟩

theorem form_at (hB : AnalyticOnNhd ℂ B (chartDomain X U e))
    (z : Coordinates X) (hz : z ∈ chartDomain X U e) :
    (form e U hU B hB).val e z = B z := by
  change raw e U B e z = B z
  rw [raw, if_pos hz, e.val.right_inv hz.1]
  have heq : (fun w => e.val (e.val.symm w)) =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.mem_nhds hz.1] with w hw
    exact e.val.right_inv hw
  rw [heq.fderiv_eq, fderiv_id]
  ext v
  rfl

#print axioms form
#print axioms form_at

end CodexAIGC.HolomorphicChartForms
