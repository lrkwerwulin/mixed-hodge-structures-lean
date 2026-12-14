import CodexAIGCPetersSteenbrinkCh02AnalyticSupports
import Mathlib.RingTheory.Regular.RegularSequence

/-! The regular-sequence definition and the three analytic examples in 2.44. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory TopologicalSpace Ch04

/-- In the terminology of §2.5, the regular sequence has length the
dimension of the ambient local ring. -/
def IsMaximalCohenMacaulay (A M : Type) [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] : Prop :=
  IsNoetherianRing A ∧ ∃ rs : List A,
    (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal A) ∧
    RingTheory.Sequence.IsRegular M rs ∧ ringKrullDim A = ↑rs.length

def IsCohenMacaulayLocalRing (A : Type) [CommRing A] : Prop :=
  ∃ h : IsLocalRing A, letI := h; IsMaximalCohenMacaulay A A

/-- The actual holomorphic stalk of the analytic structure sheaf. -/
abbrev vHolomorphicGerm (X : VManifold) (x : X.space) :=
  X.holomorphicRingPresheaf.stalk x

theorem example_2_44_smooth (X : AnalyticManifold) (x : X.space) :
    IsCohenMacaulayLocalRing (vHolomorphicGerm (manifoldAsVManifold X) x) := by
  sorry

/-- The reduced germ of a curve is the actual ambient germ modulo its
vanishing ideal, with the indicated Krull dimension. -/
theorem example_2_44_reducedCurve {X : AnalyticManifold} (Z : ClosedAnalyticSupport X)
    (x : X.space) (_ : x ∈ Z.carrier)
    (_ : ringKrullDim
      (vHolomorphicGerm (manifoldAsVManifold X) x ⧸ Z.vanishingIdeal x) = 1) :
    IsCohenMacaulayLocalRing
      (vHolomorphicGerm (manifoldAsVManifold X) x ⧸ Z.vanishingIdeal x) := by
  sorry

theorem example_2_44_finiteQuotient (X : VManifold) (x : X.space) :
    IsCohenMacaulayLocalRing (vHolomorphicGerm X x) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
