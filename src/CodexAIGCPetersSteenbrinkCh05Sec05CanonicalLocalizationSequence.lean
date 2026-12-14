import CodexAIGCPetersSteenbrinkCh05Sec05SupportLocalization
import CodexAIGCPetersSteenbrinkCh05Sec05CanonicalRelativeBoundary

/-!
# Peters–Steenbrink V, Corollary 5.50: complete canonical localization arrows

The old LocalizationExact structure allowed a connecting map to be
chosen independently. Here it is the actual cone boundary of U→X.
The MHS goal includes compatibility of THIS boundary, the clause that
was missing in the earlier LocalizationMixed record.

No arbitrary-MHS compatibility theorem is asserted. The target below
is for specified mixed structures awaiting their geometric realization.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
namespace AlgebraicClosedSupport
variable {X : ComplexVariety} {AX : Analytification X}

/-- The specified localization boundary H^n(U)→H_Z^(n+1)(X). -/
def canonicalLocalizationBoundary (P : AlgebraicClosedSupport X AX) (n : ℤ) :
    AbsoluteBetti P.Aopen.space n ⟶ P.supportCohomology (n+1) :=
  canonicalRelativeBoundary P.openMap n

/-- An exact-sequence record with the connecting arrow no longer free.
The exactness proofs reuse the deferred canonical cone LES theorem. -/
def canonicalLocalizationExact (P : AlgebraicClosedSupport X AX) :
    P.LocalizationExact where
  connecting := P.canonicalLocalizationBoundary
  exact_at_X n := (proposition_5_46_canonical_exact P.openMap n).1
  exact_at_U n := (proposition_5_46_canonical_exact P.openMap n).2.1
  exact_at_support n := (proposition_5_46_canonical_exact P.openMap n).2.2

/-- Corollary 5.50, the actual rational localization sequence with
all arrows fixed. This theorem has no additional local sorry, but
inherits the unproved cone-exactness dependency. -/
theorem corollary_5_50_canonical_exact
    (P : AlgebraicClosedSupport X AX) (n : ℤ) :
    Function.Exact (P.supportToOrdinary n).hom (P.ordinaryToOpen n).hom ∧
    Function.Exact (P.ordinaryToOpen n).hom (P.canonicalLocalizationBoundary n).hom ∧
    Function.Exact (P.canonicalLocalizationBoundary n).hom (P.supportToOrdinary (n+1)).hom :=
  proposition_5_46_canonical_exact P.openMap n

/-- Strengthen the old MHS record by identifying its connecting map
with the cone boundary and requiring that boundary to be an MHS
morphism. Both requirements are essential for the source statement. -/
def Corollary550MHSGoal
    (P : AlgebraicClosedSupport X AX) (H : P.LocalizationMixed) : Prop :=
  (∀ n : ℤ, H.exact.connecting n = P.canonicalLocalizationBoundary n) ∧
  ∀ n : ℤ,
    letI := (H.openMHS n).finite
    letI := H.supported (n+1)
    ∃ g : FieldMixedHodgeMorphism (H.openMHS n).mixed (H.supportedMHS (n+1)),
      g.linear = (P.canonicalLocalizationBoundary n).hom

end AlgebraicClosedSupport
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
