import CodexAIGCStacksAffineBlowup
import CodexAIGCStacksReesBaseChange
import CodexAIGCStacksProjectiveBaseChangeGlobal

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Graded HomogeneousIdeal
open scoped TensorProduct
open CodexAIGC.Stacks.ProjBaseChange

universe u

namespace CodexAIGC.Stacks.Blowup

variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  (I : Ideal R)

private theorem reesMap_eq_comp_baseChange (K : Ideal S)
    (hK : I.map (algebraMap R S) = K) :
    reesGradedMap (algebraMap R S) I K hK =
      (reesBaseChangeGradedHom I K hK).comp (includeRight (reesGrading I) S) :=
  GradedRingHom.ext fun x => (reesBaseChange_one_tmul _ _ hK x).symm

private theorem reesMap_irrelevant_le (K : Ideal S)
    (hK : I.map (algebraMap R S) = K) :
    irrelevant (reesGrading K) ≤
      (irrelevant (reesGrading I)).map (reesGradedMap (algebraMap R S) I K hK) := by
  rw [reesMap_eq_comp_baseChange S I K hK]
  exact irrelevant_le_map_comp (irrelevant_le_map (reesGrading I) S)
    (irrelevant_le_reesBaseChangeGradedHom I K hK)

/-- The map of affine blowups induced by extending the centre to the new base. -/
def affineBlowupBaseChange :
    blowUpSpec (I.map (algebraMap R S)) ⟶ blowUpSpec I :=
  Proj.map (reesGradedMap (algebraMap R S) I _ rfl) (reesMap_irrelevant_le S I _ rfl)

private theorem reesBaseChange_degreeZero (K : Ideal S)
    (hK : I.map (algebraMap R S) = K) :
    (reesBaseChangeGradedHom I K hK).gradedZeroRingHom.comp
      (algebraMap S ↥(grading (reesGrading I) S 0)) = (reesGradingZeroEquiv K).toRingHom := by
  apply RingHom.ext
  intro s
  apply Subtype.ext
  change reesBaseChange I K hK (↑(algebraMap S ↥(grading (reesGrading I) S 0) s) :
    S ⊗[R] reesAlgebra I) = (↑(algebraMap S ↥(reesGrading K 0) s) : reesAlgebra K)
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact (reesBaseChange I K hK).commutes s

/-- The blowup of an affine scheme commutes with flat change of base, on the
original blowup schemes and their structure morphisms. -/
theorem isPullback_affineBlowupBaseChange [Module.Flat R S] :
    IsPullback (affineBlowupBaseChange S I) (toSpec (I.map (algebraMap R S))) (toSpec I)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let K := I.map (algebraMap R S)
  let e := reesBaseChangeGradedHom I K (rfl : I.map (algebraMap R S) = K)
  let h := irrelevant_le_reesBaseChangeGradedHom I K (rfl : I.map (algebraMap R S) = K)
  have hs : Proj.map e h ≫ Proj.toSpecZero (grading (reesGrading I) S) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S ↥(grading (reesGrading I) S 0))) = toSpec K := by
    rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Proj.toSpecZero (reesGrading K) ≫ Spec.map (CommRingCat.ofHom
      ((reesBaseChangeGradedHom I K (rfl : I.map (algebraMap R S) = K)).gradedZeroRingHom.comp
        (algebraMap S ↥(grading (reesGrading I) S 0)))) = toSpec K
    rw [reesBaseChange_degreeZero]; rfl
  have square := isPullback_map_of_baseChange (reesGrading I) S
    (reesMap_irrelevant_le S I K rfl) h
    (irrelevant_le_reesBaseChangeGradedHomSymm I K (rfl : I.map (algebraMap R S) = K))
    (reesBaseChangeGradedHomSymm_comp I K (rfl : I.map (algebraMap R S) = K))
    (reesBaseChangeGradedHom_comp I K (rfl : I.map (algebraMap R S) = K))
    (reesMap_eq_comp_baseChange S I K rfl)
  rw [show Proj.map e h ≫ Proj.toSpecZero (grading (reesGrading I) S) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S ↥(grading (reesGrading I) S 0))) = _ from hs] at square
  exact square

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.affineBlowupBaseChange
#print axioms CodexAIGC.Stacks.Blowup.isPullback_affineBlowupBaseChange
