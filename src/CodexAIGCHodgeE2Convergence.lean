import CodexAIGCNormalizedMixedHodgeTheorem
import CodexAIGCPureIsomorphisms

/-! Actual E2-to-graded-cohomology comparison for normalized rational
mixed Hodge complexes. The equivalences use zero-differential page
cohomology and actual stable cycles and boundaries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open Complexification

variable (H : NormalizedRationalMixedHodgeComplex.{u})

def higherPageE2Equiv (H : NormalizedRationalMixedHodgeComplex.{u}) : (k : ℕ) → (a n : ℤ) →
    H.filtered.SpectralPage (k+2) a n ≃ₗ[ℚ] H.filtered.SpectralPage 2 a n
  | 0, a, n => LinearEquiv.refl ℚ _
  | k+1, a, n =>
    (H.filtered.zeroNextPageEquiv (k+2) a n
      (H.higherDifferential_eq_zero (k+2) (by omega) a n)
      (H.higherIncoming_eq_zero (k+2) (by omega) a n)).trans
        (higherPageE2Equiv H k a n)

theorem higherPageE2Equiv_hodge (k : ℕ) (a n p : ℤ) :
    (H.filtered.pageInductiveHodge (k+2) a n).step p=
      ((H.filtered.pageInductiveHodge 2 a n).step p).comap
        ((H.higherPageE2Equiv k a n).toLinearMap.baseChange ℂ) := by
  induction k with
  | zero => simp [higherPageE2Equiv]
  | succ k ih =>
    change (H.filtered.pageInductiveHodge ((k+2)+1) a n).step p=_
    rw [H.filtered.pageInductiveHodge_succ_of_zero (k+2) a n p
      (H.higherDifferential_eq_zero (k+2) (by omega) a n)
      (H.higherIncoming_eq_zero (k+2) (by omega) a n),ih,
      ← Submodule.comap_comp,← LinearMap.baseChange_comp]
    rfl

theorem stablePageInductiveHodge_eq (r : ℕ) (a n p : ℤ)
    (hZ : H.filtered.spectralCycles r a n=H.filtered.stableCycles a n)
    (hB : H.filtered.spectralBoundaries r a n=H.filtered.stableBoundaries a n) :
    (H.filtered.pageInductiveHodge r a n).step p=
      ((H.filtered.cohomologyGradedHodge a n).step p).comap
        ((H.filtered.pageGradedHomologyEquiv r a n hZ hB).toLinearMap.baseChange ℂ) := by
  have hthree := H.filtered.hasThreeFiltrationCriterion r
    (fun s _ => H.allPageStrictness s) a n p
  have hcmp := H.filtered.pageThreeFiltrations_stable_comparison r a n p hZ hB
  rw [hthree.1] at hcmp
  rw [← hthree.2] at hcmp
  exact (le_antisymm hcmp.2 hcmp.1).symm.trans
    (H.filtered.finiteStableHodge_comap r a n p hZ hB)

/-- Actual E2 is isomorphic to the actual weight-graded homology, and
the inductive Hodge filtration is exactly the pulled-back induced one. -/
theorem eTwo_gradedCohomology_comparison (a n : ℤ) :
    ∃ e : H.filtered.SpectralPage 2 a n ≃ₗ[ℚ] (H.filtered.cohomologyWeight n).Graded a,
      ∀ p : ℤ, (H.filtered.pageInductiveHodge 2 a n).step p=
        ((H.filtered.cohomologyGradedHodge a n).step p).comap
          (e.toLinearMap.baseChange ℂ) := by
  obtain ⟨R,hR⟩ := H.filtered.eventually_stable a n
  obtain ⟨hZ,hB⟩ := hR (R+2) (by omega)
  let t := H.higherPageE2Equiv R a n
  let g := H.filtered.pageGradedHomologyEquiv (R+2) a n hZ hB
  refine ⟨t.symm.trans g,?_⟩
  intro p
  apply Submodule.comap_injective_of_surjective
    (t.baseChange ℚ ℂ _ _).surjective
  change ((H.filtered.pageInductiveHodge 2 a n).step p).comap
    (t.toLinearMap.baseChange ℂ)=
      (((H.filtered.cohomologyGradedHodge a n).step p).comap
        ((t.symm.trans g).toLinearMap.baseChange ℂ)).comap (t.toLinearMap.baseChange ℂ)
  rw [← H.higherPageE2Equiv_hodge R a n p]
  rw [← Submodule.comap_comp,← LinearMap.baseChange_comp]
  have hcomp : (t.symm.trans g).toLinearMap.comp t.toLinearMap=g.toLinearMap := by
    ext x
    simp
  rw [hcomp]
  exact H.stablePageInductiveHodge_eq (R+2) a n p hZ hB

def eTwoGradedCohomologyEquiv (a n : ℤ) :
    H.filtered.SpectralPage 2 a n ≃ₗ[ℚ] (H.filtered.cohomologyWeight n).Graded a :=
  Classical.choose (H.eTwo_gradedCohomology_comparison a n)

theorem eTwoGradedCohomologyEquiv_hodge (a n p : ℤ) :
    (H.filtered.pageInductiveHodge 2 a n).step p=
      ((H.filtered.cohomologyGradedHodge a n).step p).comap
        ((H.eTwoGradedCohomologyEquiv a n).toLinearMap.baseChange ℂ) :=
  Classical.choose_spec (H.eTwo_gradedCohomology_comparison a n) p

def cohomologyGradedPure (a n : ℤ) :
    PureHodgeStructure ((H.filtered.cohomologyWeight n).Graded a) (a+n) where
  hodge := H.filtered.cohomologyGradedHodge a n
  opposed := H.cohomologyGraded_isPure_from_criterion H.filtered.hasThreeFiltrationCriterion a n

def eTwoGradedCohomologyMorphism (a n : ℤ) :
    PureHodgeMorphism (H.eTwoPure a n) (H.cohomologyGradedPure a n) where
  linear := (H.eTwoGradedCohomologyEquiv a n).toLinearMap
  preserves := by
    intro p
    rw [eTwoPure_hodge_step,H.eTwoGradedCohomologyEquiv_hodge a n p]
    exact Submodule.map_comap_le _ _

def eTwoGradedCohomologyIso (a n : ℤ) :
    PureHodgeCat.mk (ModuleCat.of ℚ (H.filtered.SpectralPage 2 a n)) (H.eTwoPure a n) ≅
      PureHodgeCat.mk (ModuleCat.of ℚ ((H.filtered.cohomologyWeight n).Graded a))
        (H.cohomologyGradedPure a n) :=
  PureHodgeCat.isoOfBijective (H.eTwoGradedCohomologyMorphism a n)
    (H.eTwoGradedCohomologyEquiv a n).bijective

end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
