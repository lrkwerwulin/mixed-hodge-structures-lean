import CodexAIGCPetersSteenbrinkCh05Sec03SingularCohomology
import CodexAIGCPetersSteenbrinkCh04Sec05Invariance

/-!
# Peters–Steenbrink Chapter V Theorem 5.33(iv), smooth restriction

The fifth chapter MUST recover Chapter IV's canonical mixed Hodge
structure for smooth varieties. We reuse the precise smooth
C-scheme and analytic atlas of Chapter IV as a special case of
Chapter V's finite-type C-schemes, rather than treating the two
chapters as independent and arbitrarily chosen MHS theories.

The geometric/log complex identification is still deferred.
This module formalizes the actual bridging objects and tries
to establish the cohomology carrier comparison, then records
the canonical smooth Hodge structure on that same carrier.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The actual Chapter-IV smooth finite-type scheme, viewed as a
Chapter-V complex variety; the underlying scheme is unchanged. -/
def smoothAsComplexVariety (U : SmoothVariety) : ComplexVariety where
  scheme := U.scheme
  toBase := U.toBase
  finiteType := U.finiteType
  separated := U.separated

/-- The actual Chapter-IV complex-point identification, without
changing the topological space, determines a valid Ch.V choice. -/
def smoothAnalytification (U : SmoothVariety) :
    Analytification (smoothAsComplexVariety U) where
  space := U.analytic.space
  pointEquiv := U.points

/-- The two definitions use the SAME constant sheaf and the SAME
derived global-sections computation. This equality should be
definitionally true, else a canonical isomorphism is required. -/
theorem smooth_betti_carrier_eq (U : SmoothVariety) (k : ℤ) :
    Betti (smoothAsComplexVariety U) (smoothAnalytification U) k =
      ordinaryCohomology ℚ U.analytic.space k := by
  rfl

/-- Chapter V's smooth cohomology gets exactly the weight and Hodge
filtrations already constructed in Chapter IV, not a new choice. -/
def smoothMixedFromChapterIV (U : SmoothVariety) (k : ℤ) :
    MixedStructureOnBetti (smoothAsComplexVariety U)
      (smoothAnalytification U) k := by
  letI : FiniteDimensional ℚ
      (Betti (smoothAsComplexVariety U) (smoothAnalytification U) k) := by
    rw [smooth_betti_carrier_eq]
    exact (varietyMHSCat U k).finite
  exact ⟨inferInstance, varietyMHS U k⟩

/-- A precise formulation of the smooth-agreement clause of
Theorem 5.33, for the same actual rational cohomology carrier.
No Hodge-filtration equivalence is guessed. -/
theorem theorem_5_33_iv_smooth
    (U : SmoothVariety) (k : ℤ) :
    (letI := (smoothMixedFromChapterIV U k).finite
     (smoothMixedFromChapterIV U k).mixed = varietyMHS U k) := by
  rfl

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
