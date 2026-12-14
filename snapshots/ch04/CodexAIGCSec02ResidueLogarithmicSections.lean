import CodexAIGCSec02ResidueCleanLinearity
import CodexAIGCSec02ResidueSimplePole

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace

namespace CodexAIGC.Sec02ResidueLogarithmicSections

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw Sec02ResiduePointValue
open Sec02ResidueCleanHolomorphic

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  (I : Finset (Fin D.count)) (q : ℕ) (V : Opens X.space)

private abbrev Y := (intersectionModel D I).analytic

def DerivativeLaw : Prop :=
  ∀ a : LogarithmicForm D V (I.card + q),
    formDerivative (Y D I) (cleanOpen D I V) q (cleanSection a) =
      ((-1 : ℂ)^I.card) • cleanSection (q := q + 1) (logFormDerivative D V (I.card + q) a)

private theorem boundary_complement_of_clean (y : (Y D I).space)
    (hy : (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I) :
    y ∈ (intersectionBoundary D I).divisor.openComplement := by
  let E := intersectionBoundary D I
  change y ∉ ⋃ j, E.divisor.component j
  intro h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
  exact hy ⟨(E.labels j).val, (E.labels j).property, (E.component_eq j y).mp hj⟩

/-- The clean residue and its checked pole bounds give the linear map to
logarithmic sections once compatibility with the exterior derivative holds. -/
def linear (h : DerivativeLaw D I q V) :
    LogarithmicForm D V (I.card + q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q where
  toFun a := ⟨cleanSection a, Sec02ResidueSimplePole.simplePole a, by
    change HasSimplePole (intersectionBoundary D I).divisor (stratumOpen D I V) (q + 1)
      (formDerivative (Y D I) (cleanOpen D I V) q (cleanSection a))
    rw [h a]
    let s : ℂ := (-1 : ℂ)^I.card
    let b := cleanSection (q := q + 1) (logFormDerivative D V (I.card + q) a)
    have hb : HasSimplePole (intersectionBoundary D I).divisor (stratumOpen D I V) (q + 1) b :=
      Sec02ResidueSimplePole.simplePole (q := q + 1) (logFormDerivative D V (I.card + q) a)
    intro y hy
    obtain ⟨c, N, hN⟩ := hb y hy
    refine ⟨c, s • N, ?_⟩
    intro z hz
    change s • N.val c.chart z = localEquation c z • (s • b.val c.chart z)
    rw [hN z hz, smul_comm]⟩
  map_add' a b := Subtype.ext (map_add (Sec02ResidueCleanLinearity.linear D I q V) a b)
  map_smul' s a := Subtype.ext (map_smul (Sec02ResidueCleanLinearity.linear D I q V) s a)

theorem law (h : DerivativeLaw D I q V) : Law D I q V (linear D I q V h) := by
  intro a y hy hc b e he v
  have hy' : y ∈ cleanOpen D I V := ⟨hy, boundary_complement_of_clean D I y hc⟩
  change raw a e (e.val y) v = _
  rw [raw_value a hy' e he]
  exact value_formula hy hc b e he v

#print axioms law

end CodexAIGC.Sec02ResidueLogarithmicSections
