import CodexAIGCNativeGodementStalkSplitting
import CodexAIGCNativeGodementResolutionComplex

/-! Actual: actual natural sections and the adjacent-degree
contraction identities for the Godement stalk complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev stalkDegreeObject (x : X) (A : SheafCategory R X) (n : ℕ) :=
  (godementStalkFunctor R X x).obj
    ((degreeZeroFunctor R X).obj ((quotientIterFunctor R X n).obj A))

abbrev stalkQuotientObject (x : X) (A : SheafCategory R X) (n : ℕ) :=
  (godementStalkFunctor R X x).obj ((quotientIterFunctor R X n).obj A)

def stalkDegreeRetraction (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeObject R X x A n ⟶ stalkQuotientObject R X x A n :=
  (stalkAugmentationQuotientSplitting R X x).r.app
    ((quotientIterFunctor R X n).obj A)

def stalkDegreeSection (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkQuotientObject R X x A (n+1) ⟶ stalkDegreeObject R X x A n :=
  (stalkAugmentationQuotientSplitting R X x).s.app
    ((quotientIterFunctor R X n).obj A)

def stalkContractionStep (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeObject R X x A (n+1) ⟶ stalkDegreeObject R X x A n :=
  stalkDegreeRetraction R X x A (n+1) ≫ stalkDegreeSection R X x A n

lemma stalkDegreeRetraction_naturality (x : X) {A B : SheafCategory R X}
    (f : A ⟶ B) (n : ℕ) :
    (godementStalkFunctor R X x).map ((degreeFunctor R X n).map f) ≫
      stalkDegreeRetraction R X x B n =
    stalkDegreeRetraction R X x A n ≫
      (godementStalkFunctor R X x).map ((quotientIterFunctor R X n).map f) := by
  exact (stalkAugmentationQuotientSplitting R X x).r.naturality
    ((quotientIterFunctor R X n).map f)

lemma stalkDegreeSection_naturality (x : X) {A B : SheafCategory R X}
    (f : A ⟶ B) (n : ℕ) :
    (godementStalkFunctor R X x).map ((quotientIterFunctor R X (n+1)).map f) ≫
      stalkDegreeSection R X x B n =
    stalkDegreeSection R X x A n ≫
      (godementStalkFunctor R X x).map ((degreeFunctor R X n).map f) := by
  exact (stalkAugmentationQuotientSplitting R X x).s.naturality
    ((quotientIterFunctor R X n).map f)

lemma stalkDegree_augmentation_retraction (x : X) (A : SheafCategory R X) (n : ℕ) :
    (godementStalkFunctor R X x).map
      ((augmentation R X).app ((quotientIterFunctor R X n).obj A)) ≫
        stalkDegreeRetraction R X x A n = 𝟙 _ := by
  exact NatTrans.congr_app (stalkAugmentationQuotientSplitting R X x).f_r _

lemma stalkDegree_section_projection (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeSection R X x A n ≫ (godementStalkFunctor R X x).map
      ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A)) = 𝟙 _ := by
  exact NatTrans.congr_app (stalkAugmentationQuotientSplitting R X x).s_g _

lemma stalkDegree_splitting_identity (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeRetraction R X x A n ≫ (godementStalkFunctor R X x).map
        ((augmentation R X).app ((quotientIterFunctor R X n).obj A)) +
      (godementStalkFunctor R X x).map
        ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A)) ≫
        stalkDegreeSection R X x A n = 𝟙 _ := by
  exact NatTrans.congr_app (stalkAugmentationQuotientSplitting R X x).id _

lemma stalkContractionStep_naturality (x : X) {A B : SheafCategory R X}
    (f : A ⟶ B) (n : ℕ) :
    (godementStalkFunctor R X x).map ((degreeFunctor R X (n+1)).map f) ≫
      stalkContractionStep R X x B n =
    stalkContractionStep R X x A n ≫
      (godementStalkFunctor R X x).map ((degreeFunctor R X n).map f) := by
  unfold stalkContractionStep
  rw [← Category.assoc, stalkDegreeRetraction_naturality,
    Category.assoc, stalkDegreeSection_naturality, ← Category.assoc]

def stalkDegreeDifferential (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeObject R X x A n ⟶ stalkDegreeObject R X x A (n+1) :=
  (godementStalkFunctor R X x).map ((differential R X n).app A)

def stalkDegreeAugmentation (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkQuotientObject R X x A n ⟶ stalkDegreeObject R X x A n :=
  (godementStalkFunctor R X x).map
    ((augmentation R X).app ((quotientIterFunctor R X n).obj A))

def stalkDegreeProjection (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeObject R X x A n ⟶ stalkQuotientObject R X x A (n+1) :=
  (godementStalkFunctor R X x).map
    ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A))

lemma stalkDegree_splitting_identity_canonical (x : X) (A : SheafCategory R X) (n : ℕ) :
    stalkDegreeRetraction R X x A n ≫ stalkDegreeAugmentation R X x A n +
      stalkDegreeProjection R X x A n ≫ stalkDegreeSection R X x A n = 𝟙 _ := by
  exact stalkDegree_splitting_identity R X x A n

end CodexAIGC.MixedHodge.NativeGodement





