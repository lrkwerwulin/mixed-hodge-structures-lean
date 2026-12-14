import CodexAIGCPuncturedPolydiskOrdinaryCohomology
import CodexAIGCSNCActiveBranchCoordinates
import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

/-! Cofinal ordinary cohomology comparisons for the actual divisor complement.
The circle factors are indexed by the original components through the point. -/
noncomputable section
set_option autoImplicit false

open CategoryTheory TopologicalSpace ContinuousMap

namespace CodexAIGC.SNCNormalTorusOrdinaryCohomology

open MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.ContinuousSingular MixedHodge.RingContinuousSingular
open PuncturedPolydiskNormalHomotopy SNCPuncturedPolydiskCharts
open AnalyticManifoldLocalTopology

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) {x : X.space}
variable (c : AdaptedChart D.component x)

def activeLabelEquiv : ↥(activeCoordinates D c) ≃ ↥(activeComponents D x) :=
  (SNCActiveBranchCoordinates.equiv D c).trans
    (Equiv.subtypeEquivRight (fun i => by simp [activeComponents]))

include c in
/-- Every ambient neighborhood contains a single chart neighborhood whose
punctured part is computed by the same labeled compact torus in every degree. -/
theorem neighborhoods (R : Type) [CommRing R] (V : Opens X.space) (hx : x ∈ V) :
    ∃ W : Opens X.space, W ≤ V ∧ x ∈ W ∧
      ∀ n : ℕ, Nonempty
        (ordinaryCohomology R (TopCat.of (NormalTorus (activeComponents D x))) (n : ℤ) ≅
          ordinaryCohomology R (TopCat.of (W ⊓ D.openComplement : Opens X.space)) (n : ℤ)) := by
  obtain ⟨W, r, hWV, hxW, hr, e, _⟩ := SNCPuncturedPolydiskCharts.neighborhoods D V hx c
  let K := activeCoordinates D c
  have hc : ∀ i ∈ K, c.chart.val x i = 0 :=
    fun _ hi => (Finset.mem_filter.1 hi).2.2
  let label : NormalTorus K ≃ₜ NormalTorus (activeComponents D x) :=
    Homeomorph.piCongrLeft (Y := fun _ => AddCircle (1 : ℝ)) (activeLabelEquiv D c)
  let h := e.toHomotopyEquiv.trans
    ((equiv K (c.chart.val x) r hr hc).trans label.toHomotopyEquiv)
  letI := analytic_metrizable X
  letI := analytic_stronglyLocallyContractible X
  letI := (W ⊓ D.openComplement : Opens X.space).isOpen.stronglyLocallyContractibleSpace
  letI := normal_metrizable (activeComponents D x)
  have hLC : LocallyContractibleSpace (W ⊓ D.openComplement : Opens X.space) :=
    StronglyLocallyContractibleSpace.locallyContractible
  refine ⟨W, hWV, hxW, fun n => ?_⟩
  exact ⟨(continuousCohomologyIsoOrdinary R (normal_locallyContractible (activeComponents D x)) n).symm ≪≫
    (continuousCochainHomotopyEquiv R h).toHomologyIso n ≪≫
    continuousCohomologyIsoOrdinary R hLC n⟩

end CodexAIGC.SNCNormalTorusOrdinaryCohomology

#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.activeLabelEquiv
#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.neighborhoods
