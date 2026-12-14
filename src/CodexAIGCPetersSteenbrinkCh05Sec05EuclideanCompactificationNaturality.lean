import CodexAIGCPetersSteenbrinkCh05Sec05EuclideanCompactifications
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSequenceNaturality
import CodexAIGCPetersSteenbrinkCh05Sec05SupportedHodgeEuler

/-!
# Peters–Steenbrink V, 5.53–5.54: certified comparison and its natural arrow

The actual relative pullback was already constructed in
`CanonicalModificationMHS`. Here the isomorphism statement is restricted
to the existing certified Euclidean compactifications. It is an independent
geometric proof obligation: no assertion about arbitrary topologies is used.

The map from compact-support cohomology to ordinary cohomology commutes
with that prescribed pullback. This equality uses only the relative
projection naturality and the identity of the modification over the open.

Finally, the existing geometric finite-support statement is connected to
the previously checked finite-support Euler interface. Neither this adapter
nor a chosen MHS is identified with the canonical Deligne MHS here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace EuclideanCompactification

variable {U : ComplexVariety} {AU : EuclideanAnalytification U}
  {C D : EuclideanCompactification U AU}

/-- Proposition 5.53, the specified rational comparison on certified
Euclidean realizations. The geometry is a hypothesis on all three spaces,
not an arbitrary point-bijection topology. The proof is still deferred;
compatibility with the canonical geometric MHS is a separate obligation. -/
theorem proposition_5_53_canonical_map_isIso
    (f : ProperCompactificationModification C.toAlgebraic D.toAlgebraic)
    (n : ℤ) : IsIso (f.canonicalBettiMap n) := by
  sorry

/-- The isomorphism whose forward arrow is the already specified pullback.
It inherits the preceding geometric proof obligation. -/
def modificationBettiIso
    (f : ProperCompactificationModification C.toAlgebraic D.toAlgebraic)
    (n : ℤ) : C.compactBetti n ≅ D.compactBetti n := by
  letI := proposition_5_53_canonical_map_isIso f n
  exact asIso (f.canonicalBettiMap n)

@[simp] theorem modificationBettiIso_hom
    (f : ProperCompactificationModification C.toAlgebraic D.toAlgebraic)
    (n : ℤ) : (modificationBettiIso f n).hom = f.canonicalBettiMap n := by
  rfl

/-- Proposition 5.54's prescribed H_c^n(U) -> H^n(U) is unchanged by
proper refinement of the chosen compactification. This equality does not
use the comparison-isomorphism theorem or choose a different map. -/
theorem toOrdinary_naturality
    (f : ProperCompactificationModification C.toAlgebraic D.toAlgebraic)
    (n : ℤ) : f.canonicalBettiMap n ≫ D.toOrdinary n = C.toOrdinary n := by
  have hp : f.canonicalBettiMap n ≫
      relativeToAbsolute D.toAlgebraic.boundaryInclusion.analytic n =
      relativeToAbsolute C.toAlgebraic.boundaryInclusion.analytic n ≫
        relativeOrdinaryRestriction f.modification.analytic n :=
    f.boundarySquare.topological.relativeToAbsolute_naturality n
  have hopen : relativeOrdinaryRestriction f.modification.analytic n ≫
      relativeOrdinaryRestriction D.toAlgebraic.openInclusion.analytic n =
      relativeOrdinaryRestriction C.toAlgebraic.openInclusion.analytic n := by
    unfold relativeOrdinaryRestriction
    rw [← Functor.map_comp, ← RelativeSquares.singularPullback_comp,
      f.canonicalAnalyticSquare.analyticOpenComm]
  change f.canonicalBettiMap n ≫
      (relativeToAbsolute D.toAlgebraic.boundaryInclusion.analytic n ≫
        relativeOrdinaryRestriction D.toAlgebraic.openInclusion.analytic n) =
    relativeToAbsolute C.toAlgebraic.boundaryInclusion.analytic n ≫
      relativeOrdinaryRestriction C.toAlgebraic.openInclusion.analytic n
  rw [← Category.assoc, hp, Category.assoc, hopen]

/-- The same naturality expressed using the inverse of the prescribed
comparison iso. Only this corollary needs its geometric isomorphism proof. -/
theorem toOrdinary_eq_via_modificationIso
    (f : ProperCompactificationModification C.toAlgebraic D.toAlgebraic)
    (n : ℤ) : D.toOrdinary n =
      (modificationBettiIso f n).inv ≫ C.toOrdinary n := by
  calc
    D.toOrdinary n =
        ((modificationBettiIso f n).inv ≫ (modificationBettiIso f n).hom) ≫
          D.toOrdinary n := by rw [Iso.inv_hom_id, Category.id_comp]
    _ = (modificationBettiIso f n).inv ≫ C.toOrdinary n := by
      rw [Category.assoc, modificationBettiIso_hom, toOrdinary_naturality]

/-- Adapter from the already stated Euclidean bound outside [0,N] to
the finite-set support predicate used by the Euler-class interface.
This does not introduce a second geometric finite-support theorem. -/
theorem compactBetti_hasFiniteSupport (C : EuclideanCompactification U AU) :
    CompactSupportBettiHasFiniteSupport C.toAlgebraic := by
  obtain ⟨N, hN⟩ := C.compactBetti_finite_support
  refine ⟨Finset.Icc (0 : ℤ) (N : ℤ), ?_⟩
  intro k hk
  apply hN k
  have hnot : ¬ (0 ≤ k ∧ k ≤ (N : ℤ)) := by simpa using hk
  omega

/-- A supplied fixed MHS system with an actual finite support, obtained
from the existing Euclidean finiteness theorem. No canonical-MHS choice
or compactification invariance of arbitrary MHS systems is asserted. -/
def supportedHodgeData (C : EuclideanCompactification U AU)
    (H : ∀ k : ℤ, MixedStructureOnRelative C.toAlgebraic.boundaryInclusion k) :
    SupportedCompactSupportHodgeData C.toAlgebraic where
  mixed := H
  support := C.compactBetti_hasFiniteSupport.choose
  supported := C.compactBetti_hasFiniteSupport.choose_spec

/-- The chosen geometric support gives the same Euler class as every
other valid support of the same fixed MHS system, by the existing result. -/
theorem supportedHodgeData_euler_eq_on_support
    (C : EuclideanCompactification U AU)
    (H : ∀ k : ℤ, MixedStructureOnRelative C.toAlgebraic.boundaryInclusion k)
    (s : Finset ℤ) (hs : CompactSupportBettiSupportedIn C.toAlgebraic s) :
    (C.supportedHodgeData H).euler = compactSupportHodgeEuler C.toAlgebraic H s :=
  (C.supportedHodgeData H).euler_eq_on_support s hs

end EuclideanCompactification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
