import CodexAIGCPetersSteenbrinkCh05Sec05ModificationComparisonMap
import CodexAIGCPetersSteenbrinkCh05Sec05AlgebraicRelativeSquares

/-!
# Peters–Steenbrink V, Proposition 5.53: eliminate redundant comparison data

A proper modification of the given algebraic compactifications already
specifies its commuting algebraic squares. Point compatibility forces
the corresponding analytic squares to commute. Thus the relative
pullback is determined by the modification alone; its caller need not
supply an unrelated analytic-square certificate.

The final goal type requires an isomorphism in the ACTUAL mixed Hodge
category with forward linear map equal to this pullback. It is a goal
for specified Deligne structures, NOT a theorem for arbitrary MHS.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace ProperCompactificationModification
variable {U : ComplexVariety} {AU : Analytification U}
  {C D : AlgebraicCompactification U AU}

/-- The boundary square as a genuine square of algebraic arrows. -/
def boundarySquare (f : ProperCompactificationModification C D) :
    AlgebraicRelativeSquare D.boundaryInclusion C.boundaryInclusion where
  left := f.boundaryMap
  right := f.modification
  comm := f.boundary_comm

/-- Analytic commutation is proved from the existing point identifications. -/
def canonicalAnalyticSquare (f : ProperCompactificationModification C D) :
    ProperModificationAnalyticSquare f where
  analyticBoundaryComm := f.boundarySquare.analytic_comm
  analyticOpenComm := AlgebraicAnalyticMap.analytic_eq_of_algebraic_eq
    (D.openInclusion.compose f.modification) C.openInclusion f.identity_on_U

/-- The relative pullback determined by f alone, without extra map choices. -/
def canonicalBettiMap (f : ProperCompactificationModification C D) (n : ℤ) :
    compactSupportBetti C n ⟶ compactSupportBetti D n :=
  properModificationRelativeBettiMap f f.canonicalAnalyticSquare n

/-- The specialized proper-modification map is literally the general
Observation 5.49 relative pullback, not an arbitrary isomorphism. -/
theorem canonicalBettiMap_eq_square
    (f : ProperCompactificationModification C D) (n : ℤ) :
    f.canonicalBettiMap n = f.boundarySquare.relativePullback n := by
  rfl

/-- Isomorphism target with the analytic square determined by f.
This is not asserted for arbitrary point-bijection topologies. The genuine
Euclidean specialization is stated in EuclideanCompactificationNaturality.
Auditing this Prop definition is not auditing a proof of isomorphism. -/
def CanonicalBettiMapIsIsoGoal
    (f : ProperCompactificationModification C D) (n : ℤ) : Prop :=
  Proposition553CanonicalMapIsIsoGoal f f.canonicalAnalyticSquare n

/-- The full source MHS-isomorphism assertion on fixed relative MHS.
The inverse is required in the MHS category, not merely as a linear map.
Establishing this for canonical geometric choices is still pending. -/
def Proposition553MHSGoal
    (f : ProperCompactificationModification C D) (n : ℤ)
    (HC : MixedStructureOnRelative C.boundaryInclusion n)
    (HD : MixedStructureOnRelative D.boundaryInclusion n) : Prop :=
  ∃ e : compactSupportMixedObject (C := C) (k := n) HC ≅
      compactSupportMixedObject (C := D) (k := n) HD,
    e.hom.linear = (f.canonicalBettiMap n).hom

end ProperCompactificationModification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
