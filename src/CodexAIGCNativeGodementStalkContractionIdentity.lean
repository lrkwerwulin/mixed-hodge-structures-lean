import CodexAIGCNativeGodementStalkResolutionRetraction
import Mathlib.Algebra.Homology.Homotopy

/-! Actual: the actual adjacent-degree homotopy identity.
NativeGodementStalkHomotopy supplies the chain Homotopy; no total quasi-isomorphism
is asserted by this module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma stalkContractionStep_right (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeDifferential R X x A n ≫
      stalkContractionStep R X x A n =
    stalkDegreeProjection R X x A n ≫
      stalkDegreeSection R X x A n := by
  change (godementStalkFunctor R X x).map
    ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A) ≫
      (augmentation R X).app ((quotientIterFunctor R X (n+1)).obj A)) ≫
    (stalkDegreeRetraction R X x A (n+1) ≫ stalkDegreeSection R X x A n) = _
  rw [Functor.map_comp, Category.assoc, ← Category.assoc
    ((godementStalkFunctor R X x).map ((augmentation R X).app
      ((quotientIterFunctor R X (n+1)).obj A))),
    stalkDegree_augmentation_retraction, Category.id_comp]
  rfl

lemma stalkContractionStep_left (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkContractionStep R X x A n ≫
      stalkDegreeDifferential R X x A n =
    stalkDegreeRetraction R X x A (n+1) ≫ stalkDegreeAugmentation R X x A (n+1) := by
  change (stalkDegreeRetraction R X x A (n+1) ≫ stalkDegreeSection R X x A n) ≫
    (godementStalkFunctor R X x).map
      ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A) ≫
        (augmentation R X).app ((quotientIterFunctor R X (n+1)).obj A)) = _
  rw [Functor.map_comp, Category.assoc, ← Category.assoc
    (stalkDegreeSection R X x A n), stalkDegree_section_projection, Category.id_comp]
  rfl

lemma stalkContraction_identity_succ (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeDifferential R X x A (n+1) ≫
        stalkContractionStep R X x A (n+1) +
      stalkContractionStep R X x A n ≫
        stalkDegreeDifferential R X x A n = 𝟙 _ := by
  exact (congrArg₂ (fun (f g : stalkDegreeObject R X x A (n+1) ⟶
      stalkDegreeObject R X x A (n+1)) => f + g)
    (stalkContractionStep_right R X x A (n+1))
    (stalkContractionStep_left R X x A n)).trans
      ((add_comm _ _).trans (stalkDegree_splitting_identity_canonical R X x A (n+1)))

end CodexAIGC.MixedHodge.NativeGodement





