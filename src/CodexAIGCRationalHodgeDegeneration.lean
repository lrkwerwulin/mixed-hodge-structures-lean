import CodexAIGCRationalHodgeE2
import CodexAIGCPureWeightVanishing

/-! The weight argument for d2. The direct/inductive filtration comparison
is explicit here until the Deligne strictness criterion is connected through
the scalar-extension page comparison. This conditional intermediate lemma
does not claim the complete mixed-Hodge-complex degeneration theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open Complexification

theorem eTwoDifferential_eq_zero_of_filtration_comparison
    (H : NormalizedRationalMixedHodgeComplex.{u}) (a n : ℤ)
    (hsource : ∀ p : ℤ, (H.filtered.pageDirectHodge 2 a n).step p=
      (H.filtered.pageInductiveHodge 2 a n).step p)
    (htarget : ∀ p : ℤ, (H.filtered.pageDirectHodge 2 (a-2) (n+1)).step p=
      (H.filtered.pageInductiveHodge 2 (a-2) (n+1)).step p) :
    H.filtered.spectralDifferential 2 a n=0 := by
  apply higherWeight_preserving_map_eq_zero (H.eTwoPure a n) (H.eTwoPure (a-2) (n+1))
  · intro p
    rw [eTwoPure_hodge_step,eTwoPure_hodge_step,← hsource p,← htarget p]
    exact H.filtered.spectralDifferential_preserves_directHodge 2 a n p
  · omega

end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
