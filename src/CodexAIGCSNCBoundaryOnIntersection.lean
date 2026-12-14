import CodexAIGCSNCBoundaryLabels
import CodexAIGCCoordinateSliceValues

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.SNCBoundaryOnIntersection
open MixedHodge.PetersSteenbrink.Ch04 SNCBoundaryLabels
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

def component (j : Fin (count D I)) : Set (SNCIntersectionPatch.Space D I) :=
  {y | y.val ∈ D.component (labels D I j).val}

def adapted (x : SNCIntersectionPatch.Space D I) :
    AdaptedChart (X := SNCIntersectionPatch.manifold D I) (component D I) x := by
  let c := SNCIntersectionPatch.localData D I x
  let hb : c.adapted.branches-I.card ≤ X.dimension-I.card :=
    Nat.sub_le_sub_right c.adapted.branches_le I.card
  refine {
    chart := SNCIntersectionPatch.selectedChart D I x
    contains := SNCIntersectionPatch.covers D I x
    branches := c.adapted.branches-I.card
    branches_le := hb
    label := embedding c
    component_equation := ?_
  }
  intro j y hy
  have hy' : y.val ∈ c.adapted.chart.val.source := hy
  have hc (a : Fin (c.adapted.branches-I.card)) :
      (SNCIntersectionPatch.selectedChart D I x).val y (Fin.castLE hb a) =
        c.adapted.chart.val y.val (Fin.castLE c.adapted.branches_le (tail c a)) := by
    rw [CoordinateSliceValues.chart_coordinate]
    apply congrArg (c.adapted.chart.val y.val)
    apply Fin.ext
    rfl
  change y.val ∈ D.component (labels D I j).val ↔
    ∃ a : Fin (c.adapted.branches-I.card), embedding c a = j ∧
      (SNCIntersectionPatch.selectedChart D I x).val y (Fin.castLE hb a) = 0
  rw [c.adapted.component_equation (labels D I j).val y.val hy']
  constructor
  · rintro ⟨a,ha,hz⟩
    have hn : c.adapted.label a ∉ I := by rw [ha]; exact (labels D I j).property
    obtain ⟨b,hb'⟩ := tail_surjective c a hn
    refine ⟨b,?_,?_⟩
    · apply (labels D I).injective
      apply Subtype.ext
      rw [label_value,hb']
      exact ha
    · rw [hc,hb']
      exact hz
  · rintro ⟨a,ha,hz⟩
    refine ⟨tail c a,?_,?_⟩
    · have he := label_value c a
      rw [ha] at he
      exact he.symm
    · rw [hc] at hz
      exact hz

def divisor : SimpleNormalCrossingDivisor (SNCIntersectionPatch.manifold D I) where
  count := count D I
  component := component D I
  component_closed j := (D.component_closed (labels D I j).val).preimage continuous_subtype_val
  adapted x := ⟨adapted D I x⟩

theorem component_eq (j : Fin (count D I)) (x : SNCIntersectionPatch.Space D I) :
    x ∈ (divisor D I).component j ↔ x.val ∈ D.component (labels D I j).val := Iff.rfl

end CodexAIGC.SNCBoundaryOnIntersection
