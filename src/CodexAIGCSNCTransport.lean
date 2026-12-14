import CodexAIGCHolomorphicHomeomorphChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.SNCTransport
open MixedHodge.PetersSteenbrink.Ch04
variable {A B : AnalyticManifold} (h : B.space ≃ₜ A.space) (hd : A.dimension = B.dimension)
  (HF : HolomorphicHomeomorphChart.Forward h) (HI : HolomorphicHomeomorphChart.Inverse h)
  (D : SimpleNormalCrossingDivisor A)

def component (j : Fin D.count) : Set B.space := h ⁻¹' D.component j

def adapted (x : B.space) : AdaptedChart (component h D) x := by
  let c := Classical.choice (D.adapted (h x))
  let hb : c.branches ≤ B.dimension := c.branches_le.trans_eq hd
  refine {
    chart := HolomorphicHomeomorphChart.chart h hd HF HI c.chart
    contains := c.contains
    branches := c.branches
    branches_le := hb
    label := c.label
    component_equation := ?_
  }
  intro j y hy
  have hy' : h y ∈ c.chart.val.source := hy
  change h y ∈ D.component j ↔ ∃ a : Fin c.branches, c.label a = j ∧
    CoordinateSliceFrame.castCoordinates hd (c.chart.val (h y)) (Fin.castLE hb a) = 0
  have he (a : Fin c.branches) :
      CoordinateSliceFrame.castCoordinates hd (c.chart.val (h y)) (Fin.castLE hb a) =
        c.chart.val (h y) (Fin.castLE c.branches_le a) := by
    rw [CoordinateSliceFrame.cast_apply]
    apply congrArg (c.chart.val (h y))
    apply Fin.ext
    rfl
  simp only [he]
  exact c.component_equation j (h y) hy'

def divisor : SimpleNormalCrossingDivisor B where
  count := D.count
  component := component h D
  component_closed j := (D.component_closed j).preimage h.continuous
  adapted x := ⟨adapted h hd HF HI D x⟩

theorem component_eq (j : Fin D.count) (y : B.space) :
    y ∈ (divisor h hd HF HI D).component j ↔ h y ∈ D.component j := Iff.rfl

end CodexAIGC.SNCTransport
