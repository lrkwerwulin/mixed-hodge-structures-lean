import CodexAIGCGenericAugmentedNextPageCoherence
import CodexAIGCGeneralMixedEOneAugmentedIsomorphism

/-! Prepared and unverified. Genuine higher-page scalar augmentations are
isomorphisms by actual short-complex homology recursion, starting from the
defining graded comparison through the derived E1 isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S) (hf : f.Flat)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

theorem augmentedSpectralPageComparison_zero (a n : ℤ) :
    augmentedSpectralPageComparison f b 0 a n = augmentedEOneComparison f b a n := rfl

include hf in
theorem augmentedSpectralPageComparison_isIso_from_eOne
    (h : ∀ a n : ℤ, IsIso (augmentedEOneComparison f b a n))
    (t : ℕ) (a n : ℤ) : IsIso (augmentedSpectralPageComparison f b t a n) := by
  have hall : ∀ t : ℕ, ∀ a n : ℤ,
      IsIso (augmentedSpectralPageComparison f b t a n) := by
    intro t
    induction t with
    | zero =>
      intro a n
      rw [augmentedSpectralPageComparison_zero]
      exact h a n
    | succ t ih =>
      intro a n
      letI := extendScalars_preservesHomology f hf
      have hs := homologicalNextPageAugmentation_isIso f hf b t ih a n
      rw [homologicalNextPageAugmentation_eq f hf b t a n] at hs
      exact hs
  exact hall t a n
end CodexAIGC.MixedHodge.BoundedWeightedCochain

namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem augmentedSpectralComparison_isIso (t : ℕ) (a n : ℤ) :
    IsIso (BoundedWeightedCochain.augmentedSpectralPageComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison t a n) := by
  let K := CanonicalRationalization.Carrier R
  letI : Module.Free K ℂ := Module.Free.of_divisionRing K ℂ
  letI : Module.Flat K ℂ := Module.Flat.of_free
  have hf : (algebraMap K ℂ).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  exact BoundedWeightedCochain.augmentedSpectralPageComparison_isIso_from_eOne
    (algebraMap K ℂ) hf H.secondComparison (H.augmentedEOneComparison_isIso) t a n

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex