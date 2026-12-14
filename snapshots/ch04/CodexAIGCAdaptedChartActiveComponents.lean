import CodexAIGCLogarithmicTopWeightSplit

/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
Count only branches passing through the chosen point. The actual component
equation and the injective chart labels identify these with the actual global
divisor components through that point. This supplies the index/cardinality
bridge for the source/target top-rank comparison; it asserts no Phi QI.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CodexAIGC.AdaptedChartActiveComponents
open MixedHodge.PetersSteenbrink.Ch04
attribute [local instance] Classical.propDecidable

abbrev ComponentAt {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (x : X.space) := {i : Fin D.count // x ∈ D.component i}

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x)

abbrev BranchAt :=
  {i : Fin c.branches // c.chart.val x (Fin.castLE c.branches_le i) = 0}

def activeCoordinates : Finset (Fin X.dimension) :=
  (LogarithmicTopWeightSplit.branches c).filter (fun j => c.chart.val x j = 0)

theorem activeCoordinates_subset :
    activeCoordinates c ⊆ LogarithmicTopWeightSplit.branches c :=
  Finset.filter_subset _ _

def branchToComponent (b : BranchAt c) : ComponentAt D x :=
  ⟨c.label b.val,
    (c.component_equation (c.label b.val) x c.contains).mpr ⟨b.val, rfl, b.property⟩⟩

theorem branchToComponent_bijective : Function.Bijective (branchToComponent c) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply c.label.injective
    exact congrArg Subtype.val h
  · intro i
    obtain ⟨b, hb, hzero⟩ := (c.component_equation i.val x c.contains).mp i.property
    exact ⟨⟨b, hzero⟩, Subtype.ext hb⟩

def branchToCoordinate (b : BranchAt c) : ↥(activeCoordinates c) :=
  ⟨Fin.castLE c.branches_le b.val, by
    apply Finset.mem_filter.mpr
    refine ⟨?_, b.property⟩
    simp only [LogarithmicTopWeightSplit.branches, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact b.val.isLt⟩

theorem branchToCoordinate_bijective : Function.Bijective (branchToCoordinate c) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun k : ↥(activeCoordinates c) => k.val.val) h
  · intro j
    have hj := Finset.mem_filter.mp j.property
    have hlt : j.val.val < c.branches := (Finset.mem_filter.mp hj.1).2
    let b : Fin c.branches := ⟨j.val.val, hlt⟩
    have he : Fin.castLE c.branches_le b = j.val := Fin.ext rfl
    refine ⟨⟨b, ?_⟩, ?_⟩
    · rw [he]
      exact hj.2
    · apply Subtype.ext
      exact he

def activeCoordinateComponentEquiv : ↥(activeCoordinates c) ≃ ComponentAt D x :=
  (Equiv.ofBijective (branchToCoordinate c) (branchToCoordinate_bijective c)).symm.trans
    (Equiv.ofBijective (branchToComponent c) (branchToComponent_bijective c))

theorem activeCoordinates_card :
    (activeCoordinates c).card = Fintype.card (ComponentAt D x) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (activeCoordinateComponentEquiv c)

def activeFaces (m : ℕ) : Finset (Finset (Fin X.dimension)) :=
  (LogarithmicTopWeightSplit.faces c m).filter (fun K => K ⊆ activeCoordinates c)

theorem activeFaces_eq_powersetCard (m : ℕ) :
    activeFaces c m = (activeCoordinates c).powersetCard m := by
  ext K
  simp only [activeFaces, LogarithmicTopWeightSplit.faces, Finset.mem_filter,
    Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · intro h
    exact ⟨h.2, h.1.2⟩
  · intro h
    exact ⟨⟨h.1.trans (activeCoordinates_subset c), h.2⟩, h.1⟩

theorem activeFaces_card (m : ℕ) :
    (activeFaces c m).card = ((activeCoordinates c).card).choose m := by
  rw [activeFaces_eq_powersetCard, Finset.card_powersetCard]

theorem activeFaces_card_components (m : ℕ) :
    (activeFaces c m).card = (Fintype.card (ComponentAt D x)).choose m := by
  rw [activeFaces_card, activeCoordinates_card]

end CodexAIGC.AdaptedChartActiveComponents

#print axioms CodexAIGC.AdaptedChartActiveComponents.branchToComponent_bijective
#print axioms CodexAIGC.AdaptedChartActiveComponents.branchToCoordinate_bijective
#print axioms CodexAIGC.AdaptedChartActiveComponents.activeCoordinateComponentEquiv
#print axioms CodexAIGC.AdaptedChartActiveComponents.activeCoordinates_card
#print axioms CodexAIGC.AdaptedChartActiveComponents.activeFaces_eq_powersetCard
#print axioms CodexAIGC.AdaptedChartActiveComponents.activeFaces_card_components
