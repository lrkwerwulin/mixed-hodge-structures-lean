import CodexAIGCSNCPuncturedPolydiskCharts

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.SNCActiveBranchCoordinates

open MixedHodge.PetersSteenbrink.Ch04 SNCPuncturedPolydiskCharts

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {x : X.space} (c : AdaptedChart D.component x)

/-- The punctured directions carry exactly the labels of the original divisor
components through the chart center. -/
def equiv : ↥(activeCoordinates D c) ≃ {i // x ∈ D.component i} := by
  let branch (j : ↥(activeCoordinates D c)) : Fin c.branches :=
    ⟨j.val.val, (Finset.mem_filter.1 j.property).2.1⟩
  have hbranch (j : ↥(activeCoordinates D c)) :
      Fin.castLE c.branches_le (branch j) = j.val := Fin.ext rfl
  let label (j : ↥(activeCoordinates D c)) : {i // x ∈ D.component i} :=
    ⟨c.label (branch j), (c.component_equation _ x c.contains).2
      ⟨branch j, rfl, by
        rw [hbranch]
        exact (Finset.mem_filter.1 j.property).2.2⟩⟩
  apply Equiv.ofBijective label
  constructor
  · intro i j h
    have he : branch i = branch j := c.label.injective (congrArg Subtype.val h)
    exact Subtype.ext ((hbranch i).symm.trans ((congrArg (Fin.castLE c.branches_le) he).trans (hbranch j)))
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, hz⟩ := (c.component_equation i x c.contains).1 hi
    let k : ↥(activeCoordinates D c) := ⟨Fin.castLE c.branches_le j,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt, hz⟩⟩
    exact ⟨k, Subtype.ext ((congrArg c.label (show branch k = j from Fin.ext rfl)).trans hj)⟩

#print axioms equiv

end CodexAIGC.SNCActiveBranchCoordinates
