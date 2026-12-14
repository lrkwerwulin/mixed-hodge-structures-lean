import CodexAIGCSec02ResidueWeightEpi
import CodexAIGCSec02HolomorphicResidueAssembly
import CodexAIGCSec02ResidueLowerWeightChain
import CodexAIGCSec02OrdinaryResidueFactor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

theorem exists_residueSum {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    ∃! r : (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ residueSumTarget D m,
      ∀ I : IntersectionIndex D m,
        r ≫ ordinarySummandRestriction D m I =
          (by simpa [I.property] using restrictedResidue D I.val) := by
  exact residueCoproduct_lift D m (fun I => by simpa [I.property] using restrictedResidue D I.val)

def residueSum {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :=
  Classical.choose (exists_residueSum D m)

theorem residueSum_annihilates_lower_weight {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (logWeight D).gradedInclusion m ≫ residueSum D m = 0 := by
  apply residueSummand_hom_ext D m
  rintro ⟨I, hI⟩
  subst m
  let J : IntersectionIndex D I.card := ⟨I, rfl⟩
  have hsum : residueSum D I.card ≫ ordinarySummandRestriction D I.card J =
      restrictedResidue D I :=
    (Classical.choose_spec (exists_residueSum D I.card)).1 J
  change ((logWeight D).gradedInclusion (I.card : ℤ) ≫ residueSum D I.card) ≫
    ordinarySummandRestriction D I.card J = 0 ≫ ordinarySummandRestriction D I.card J
  rw [Category.assoc, hsum, zero_comp]
  let g := (logWeight D).gradedInclusion (I.card : ℤ)
  let j := ordinaryResidueInclusion D I
  haveI : Mono j := Sec02OrdinaryResidueFactor.inclusion_mono D I
  change g ≫ restrictedResidue D I = 0
  have hg : g ≫ (logWeightSubcomplex D I.card).arrow =
      (logWeightSubcomplex D ((I.card : ℤ) - 1)).arrow := by
    unfold g
    exact Subobject.ofLE_arrow _
  have hz : (logWeightSubcomplex D ((I.card : ℤ) - 1)).arrow ≫ residueMap D I = 0 :=
    Sec02ResidueLowerWeight.weight_chain_zero D I (residueMap D I)
      (residueMap_local_formula D I) (by omega)
  apply (cancel_mono j).1
  change (g ≫ restrictedResidue D I) ≫ ordinaryResidueInclusion D I = 0 ≫ _
  rw [Category.assoc, restrictedResidue_factors D I, ← Category.assoc, hg, hz, zero_comp]

def gradedResidue {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    (logWeight D).graded m ⟶ residueSumTarget D m :=
  cokernel.desc _ (residueSum D m) (residueSum_annihilates_lower_weight D m)

/-- Each summand of the graded residue comes from the same restricted
Definition 4.5 map. -/
theorem gradedResidue_component {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    (logWeight D).gradedProjection m ≫ gradedResidue D m ≫
        ordinarySummandRestriction D m I =
      (by simpa only [logWeight, I.property] using restrictedResidue D I.val) := by
  rw [← Category.assoc, gradedResidue, Increasing.gradedProjection, cokernel.π_desc]
  exact (Classical.choose_spec (exists_residueSum D m)).1 I

/-- Lemma 4.6 asserts an isomorphism of complexes, stronger than a quasi-isomorphism. -/
theorem lemma_4_6_graded_isomorphism {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) : IsIso (gradedResidue D m) := by
  refine Sec02ResidueWeightEpi.graded_isIso D m (residueSum D m)
    (ordinarySummandRestriction D m) ?_ (residueSummand_product D m)
    (residueSum_annihilates_lower_weight D m)
  rintro ⟨I, hI⟩
  subst m
  let J : IntersectionIndex D I.card := ⟨I, rfl⟩
  have hsum : residueSum D I.card ≫ ordinarySummandRestriction D I.card J = restrictedResidue D I :=
    (Classical.choose_spec (exists_residueSum D I.card)).1 J
  change (residueSum D I.card ≫ ordinarySummandRestriction D I.card J) ≫
      ordinaryResidueInclusion D I =
    (logWeightSubcomplex D I.card).arrow ≫ residueMap D I
  rw [hsum, restrictedResidue_factors D I]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
