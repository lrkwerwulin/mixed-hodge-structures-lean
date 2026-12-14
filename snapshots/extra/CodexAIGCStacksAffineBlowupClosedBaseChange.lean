import CodexAIGCStacksAffineBlowupBaseChange
import CodexAIGCStacksProjGradedSurjection

/-!
# The closed comparison for arbitrary change of affine base

The canonical map from the blowup in the extended ideal to the base change of
the original blowup factors through Proj of the tensor product Rees algebra.
The graded quotient gives the closed immersion.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
open CodexAIGC.Stacks.ProjBaseChange

universe u

namespace CodexAIGC.Stacks.Blowup

variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)

private theorem isPullback_tensorProj :
    IsPullback
      (Proj.toSpecZero (grading (reesGrading I) S) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S ↥(grading (reesGrading I) S 0))))
      (map (reesGrading I) S)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) (toSpec I) :=
  (isPullback_map_Spec (reesGrading I) S).flip

/-- The natural map comparing the blowup of the extended ideal with the
base change of the original blowup. -/
def affineBlowupToBaseChange :
    blowUpSpec (I.map (algebraMap R S)) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) (toSpec I) :=
  Proj.map (reesBaseChangeGradedHom I _ rfl) (irrelevant_le_reesBaseChangeGradedHom I _ rfl) ≫
    (isPullback_tensorProj S I).isoPullback.hom

/-- The comparison is a closed immersion without a flatness assumption. -/
theorem isClosedImmersion_affineBlowupToBaseChange :
    IsClosedImmersion (affineBlowupToBaseChange S I) := by
  let K := I.map (algebraMap R S)
  haveI : IsClosedImmersion (Proj.map (reesBaseChangeGradedHom I K rfl)
      (irrelevant_le_reesBaseChangeGradedHom I K rfl)) :=
    CodexAIGC.Stacks.ProjGradedSurjection.isClosedImmersion_map_of_surjective
      (reesBaseChangeGradedHom I K rfl) (reesBaseChange_surjective I K rfl)
  unfold affineBlowupToBaseChange
  infer_instance

/-- The comparison commutes with the structure morphism to the new base. -/
theorem affineBlowupToBaseChange_fst :
    affineBlowupToBaseChange S I ≫ pullback.fst _ _ =
      toSpec (I.map (algebraMap R S)) := by
  let K := I.map (algebraMap R S)
  let h := reesBaseChangeGradedHom I K rfl
  have hzero : h.gradedZeroRingHom.comp (algebraMap S ↥(grading (reesGrading I) S 0)) =
      (reesGradingZeroEquiv K).toRingHom := by
    apply RingHom.ext
    intro s
    apply Subtype.ext
    change reesBaseChange I K rfl (↑(algebraMap S ↥(grading (reesGrading I) S 0) s) :
      S ⊗[R] reesAlgebra I) = (↑(algebraMap S ↥(reesGrading K 0) s) : reesAlgebra K)
    rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact (reesBaseChange I K rfl).commutes s
  rw [affineBlowupToBaseChange, Category.assoc, IsPullback.isoPullback_hom_fst,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Proj.toSpecZero (reesGrading K) ≫ Spec.map (CommRingCat.ofHom
    (h.gradedZeroRingHom.comp (algebraMap S ↥(grading (reesGrading I) S 0)))) = toSpec K
  rw [hzero]
  rfl

/-- The projection to the original blowup is the map of Rees models
induced by the base ring homomorphism. -/
theorem affineBlowupToBaseChange_snd :
    affineBlowupToBaseChange S I ≫ pullback.snd _ _ = affineBlowupBaseChange S I := by
  let K := I.map (algebraMap R S)
  have h : (reesBaseChangeGradedHom I K rfl).comp (includeRight (reesGrading I) S) =
      reesGradedMap (algebraMap R S) I K rfl :=
    GradedRingHom.ext fun x => reesBaseChange_one_tmul I K rfl x
  rw [affineBlowupToBaseChange, Category.assoc, IsPullback.isoPullback_hom_snd]
  unfold map affineBlowupBaseChange
  rw [← Proj.map_comp]
  exact Proj.map_congr h _ _

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.isClosedImmersion_affineBlowupToBaseChange
#print axioms CodexAIGC.Stacks.Blowup.affineBlowupToBaseChange_fst
#print axioms CodexAIGC.Stacks.Blowup.affineBlowupToBaseChange_snd
