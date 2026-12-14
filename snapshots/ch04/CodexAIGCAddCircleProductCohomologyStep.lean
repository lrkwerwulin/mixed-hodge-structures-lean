import CodexAIGCAddCircleProductRestrictionDifference

/-! The actual Mayer–Vietoris maps for a circle times a space yield
the cohomology degree-zero comparison and the positive-degree splitting. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex

namespace CodexAIGC.AddCircleTwoArcCover

open MixedHodge.RingContinuousSingular TorusMayerVietoris

variable (R : Type) [CommRing R] (Y : Type) [TopologicalSpace Y]

private abbrev H (n : ℕ) := continuousCohomology R Y n
private abbrev HC (n : ℕ) := continuousCohomology R (Circle × Y) n

private def restrictionToPair (n : ℕ) : HC R Y n →ₗ[R] pairCohomology R Y n :=
  (rectanglePairEquiv R Y n).symm.toLinearMap.comp
    (binaryCoverRestriction R (leftRect Y) (rightRect Y) (rectangle_cover Y) n).hom

private def connectingFromPair (n : ℕ) : pairCohomology R Y n →ₗ[R] HC R Y (n + 1) :=
  (binaryCoverConnecting R (leftRect Y) (rightRect Y) (rectangle_cover Y) n).hom.comp
    (overlapPairEquiv R Y n).symm.toLinearMap

private theorem difference_commutes (n : ℕ) :
    (binaryCoverDifference R (leftRect Y) (rightRect Y) n).hom.comp
      (rectanglePairEquiv R Y n).toLinearMap =
    (overlapPairEquiv R Y n).symm.toLinearMap.comp (diagonalDifference R (H R Y n)) := by
  apply LinearMap.ext
  intro x
  apply (overlapPairEquiv R Y n).injective
  change overlapPairEquiv R Y n
      ((binaryCoverDifference R (leftRect Y) (rightRect Y) n).hom (rectanglePairEquiv R Y n x)) =
    overlapPairEquiv R Y n ((overlapPairEquiv R Y n).symm (diagonalDifference R (H R Y n) x))
  rw [LinearEquiv.apply_symm_apply]
  exact rectangleDifference_diagonal R Y n x

private theorem restriction_commutes (n : ℕ) :
    (binaryCoverRestriction R (leftRect Y) (rightRect Y) (rectangle_cover Y) n).hom.comp
      (LinearEquiv.refl R (HC R Y n)).toLinearMap =
    (rectanglePairEquiv R Y n).toLinearMap.comp (restrictionToPair R Y n) := by
  apply LinearMap.ext
  intro x
  let e := rectanglePairEquiv R Y n
  let r := (binaryCoverRestriction R (leftRect Y) (rightRect Y) (rectangle_cover Y) n).hom
  change r x = e (e.symm (r x))
  rw [LinearEquiv.apply_symm_apply]

private theorem exact_at_pair (n : ℕ) :
    Function.Exact (restrictionToPair R Y n) (diagonalDifference R (H R Y n)) :=
  (Function.Exact.iff_of_ladder_linearEquiv (restriction_commutes R Y n)
    (difference_commutes R Y n)).mp
      (binaryCover_exact_at_pair R (leftRect Y) (rightRect Y) (rectangle_cover Y) n)

/-- At zero, restriction is injective and its image is the diagonal. -/
theorem circleProductCohomologyZero :
    Nonempty (HC R Y 0 ≃ₗ[R] H R Y 0) := by
  let u := restrictionToPair R Y 0
  let p := (LinearMap.fst R (H R Y 0) (H R Y 0)).comp u
  have hu : Function.Injective u :=
    (rectanglePairEquiv R Y 0).symm.injective.comp
      (binaryCoverRestriction_zero_injective R (leftRect Y) (rightRect Y) (rectangle_cover Y))
  have h := exact_at_pair R Y 0
  have hdiag (x : HC R Y 0) : (u x).1 = (u x).2 :=
    sub_eq_zero.mp (congrArg Prod.fst (h.apply_apply_eq_zero x))
  refine ⟨LinearEquiv.ofBijective p ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply hu
    change (u x).1 = (u y).1 at hxy
    exact Prod.ext hxy ((hdiag x).symm.trans (hxy.trans (hdiag y)))
  · intro x
    obtain ⟨y, hy⟩ := (h (x, x)).mp (by simp)
    exact ⟨y, congrArg Prod.fst hy⟩

/-- The two terms are the neighboring degrees on the second factor.
The section of the upper-degree quotient exists by projectivity. -/
theorem circleProductCohomologySucc (n : ℕ) [Module.Projective R (H R Y (n + 1))] :
    Nonempty (HC R Y (n + 1) ≃ₗ[R] (H R Y n × H R Y (n + 1))) := by
  let t := connectingFromPair R Y n
  let u := restrictionToPair R Y (n + 1)
  have connecting_commutes :
      (binaryCoverConnecting R (leftRect Y) (rightRect Y) (rectangle_cover Y) n).hom.comp
        (overlapPairEquiv R Y n).symm.toLinearMap =
      (LinearEquiv.refl R (HC R Y (n + 1))).toLinearMap.comp t := rfl
  have h₁ : Function.Exact (diagonalDifference R (H R Y n)) t :=
    (Function.Exact.iff_of_ladder_linearEquiv (difference_commutes R Y n)
      connecting_commutes).mp
        (binaryCover_exact_at_intersection R (leftRect Y) (rightRect Y) (rectangle_cover Y) n)
  have h₂ : Function.Exact t u :=
    (Function.Exact.iff_of_ladder_linearEquiv connecting_commutes
      (restriction_commutes R Y (n + 1))).mp
        (binaryCover_exact_at_ambient R (leftRect Y) (rightRect Y) (rectangle_cover Y) n)
  obtain ⟨e⟩ := TorusMayerVietoris.split t u h₁ h₂ (exact_at_pair R Y (n + 1))
  exact ⟨e.symm⟩

end CodexAIGC.AddCircleTwoArcCover

#print axioms CodexAIGC.AddCircleTwoArcCover.circleProductCohomologyZero
#print axioms CodexAIGC.AddCircleTwoArcCover.circleProductCohomologySucc
