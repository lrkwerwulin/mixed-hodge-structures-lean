import CodexAIGCPetersSteenbrinkCh05Sec05SupportedHodgeEuler
import CodexAIGCPetersSteenbrinkCh05Sec05CanonicalModificationMHS
import CodexAIGCFieldGradedPureGrothendieck

/-!
# Peters–Steenbrink V, 5.53: conditional invariance of the Hodge Euler class

The two mixed Hodge structures in every degree are fixed inputs. The
comparison hypothesis is the existing Proposition553MHSGoal: an isomorphism
in the actual mixed Hodge category whose forward linear map is the specified
proper-modification pullback. No compatibility of arbitrary structures is
asserted, and the geometric construction of that comparison is not proved
here.

The finite cohomological supports on the two sides may differ. We reuse the
existing support-independence theorem to pass to their union, and reuse
pureGrothendieckClass_iso in each degree. The argument does not use the
geometric rational-isomorphism or finite-support existence statements.

-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CategoryTheory
open scoped BigOperators

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

variable {U : ComplexVariety} {AU : Analytification U}
  {C D : AlgebraicCompactification U AU}

namespace ProperCompactificationModification

/-- Fixed MHS systems have equal compact-support Hodge Euler classes when
the prescribed modification pullback is an MHS isomorphism in every degree.
Each side may use its own valid finite support. The equality of the forward
map in Proposition553MHSGoal anchors the hypothesis to the geometric map;
the Grothendieck-class calculation itself only needs the supplied MHS iso. -/
theorem compactSupportHodgeEuler_eq_of_mhs_comparison
    (f : ProperCompactificationModification C D)
    (HC : ∀ n : ℤ, MixedStructureOnRelative C.boundaryInclusion n)
    (HD : ∀ n : ℤ, MixedStructureOnRelative D.boundaryInclusion n)
    (hMHS : ∀ n : ℤ, f.Proposition553MHSGoal n (HC n) (HD n))
    (s t : Finset ℤ)
    (hs : CompactSupportBettiSupportedIn C s)
    (ht : CompactSupportBettiSupportedIn D t) :
    compactSupportHodgeEuler C HC s = compactSupportHodgeEuler D HD t := by
  classical
  have hterm (n : ℤ) :
      compactSupportSignedHodgeClass (C := C) (HC n) =
        compactSupportSignedHodgeClass (C := D) (HD n) := by
    obtain ⟨e, _hcanonical⟩ := hMHS n
    have hclass := FieldMixedHodgeCat.pureGrothendieckClass_iso e
    simp only [compactSupportSignedHodgeClass, hclass]
  have hs_union : CompactSupportBettiSupportedIn C (s ∪ t) :=
    hs.mono Finset.subset_union_left
  have ht_union : CompactSupportBettiSupportedIn D (s ∪ t) :=
    ht.mono Finset.subset_union_right
  calc
    compactSupportHodgeEuler C HC s = compactSupportHodgeEuler C HC (s ∪ t) :=
      compactSupportHodgeEuler_support_independent C HC s (s ∪ t) hs hs_union
    _ = compactSupportHodgeEuler D HD (s ∪ t) := by
      rw [compactSupportHodgeEuler_eq_sum_signed C HC (s ∪ t),
        compactSupportHodgeEuler_eq_sum_signed D HD (s ∪ t)]
      apply Finset.sum_congr rfl
      intro n _hn
      exact hterm n
    _ = compactSupportHodgeEuler D HD t :=
      (compactSupportHodgeEuler_support_independent D HD t (s ∪ t) ht ht_union).symm

end ProperCompactificationModification

namespace SupportedCompactSupportHodgeData

/-- The same conditional invariance for the existing supported-data API.
The two structures and their supports are supplied independently; only the
explicit MHS comparison relates them. -/
theorem euler_eq_of_modification_mhs
    (f : ProperCompactificationModification C D)
    (HC : SupportedCompactSupportHodgeData C)
    (HD : SupportedCompactSupportHodgeData D)
    (hMHS : ∀ n : ℤ, f.Proposition553MHSGoal n (HC.mixed n) (HD.mixed n)) :
    HC.euler = HD.euler :=
  f.compactSupportHodgeEuler_eq_of_mhs_comparison
    HC.mixed HD.mixed hMHS HC.support HD.support HC.supported HD.supported

/-- Two fixed supported MHS systems have the same Euler class if their
prescribed maps to one common refinement are MHS isomorphisms. This is
conditional compactification independence, not a construction of the
canonical geometric MHS or its comparison maps. -/
theorem euler_eq_of_common_refinement_mhs
    {E : AlgebraicCompactification U AU}
    (f : ProperCompactificationModification C E)
    (g : ProperCompactificationModification D E)
    (HC : SupportedCompactSupportHodgeData C)
    (HD : SupportedCompactSupportHodgeData D)
    (HE : SupportedCompactSupportHodgeData E)
    (hf : ∀ n : ℤ, f.Proposition553MHSGoal n (HC.mixed n) (HE.mixed n))
    (hg : ∀ n : ℤ, g.Proposition553MHSGoal n (HD.mixed n) (HE.mixed n)) :
    HC.euler = HD.euler :=
  (euler_eq_of_modification_mhs f HC HE hf).trans
    (euler_eq_of_modification_mhs g HD HE hg).symm

end SupportedCompactSupportHodgeData
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
