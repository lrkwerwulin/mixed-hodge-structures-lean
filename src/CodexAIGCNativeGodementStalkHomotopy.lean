import CodexAIGCNativeGodementStalkContractionIdentity
import CodexAIGCNativeGodementAugmentationNaturality

/-! Actual: the actual stalk augmentation and native chain
homotopy between the identity and augmentation after retraction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

@[simp] lemma stalkResolutionComplex_d (x : X) (A : SheafCategory R X) (n : ℕ) :
    (stalkResolutionComplex R X x A).d n (n+1) =
      (godementStalkFunctor R X x).map ((differential R X n).app A) := by
  simp only [stalkResolutionComplex, Functor.mapHomologicalComplex_obj_d,
    resolutionFunctor_d]

def stalkResolutionContractionStep (x : X) (A : SheafCategory R X) (n : ℕ) :
    (stalkResolutionComplex R X x A).X (n+1) ⟶
      (stalkResolutionComplex R X x A).X n :=
  stalkContractionStep R X x A n

lemma stalkResolutionAugmentation_zero_condition (x : X) (A : SheafCategory R X) :
    (godementStalkFunctor R X x).map ((augmentation R X).app A) ≫
      (stalkResolutionComplex R X x A).d 0 1 = 0 := by
  rw [stalkResolutionComplex_d, ← Functor.map_comp]
  have hz := (resolutionAugmentation R X A).comm 0 1
  rw [resolutionAugmentation_f_zero, resolutionFunctor_d,
    HomologicalComplex.single_obj_d, zero_comp] at hz
  rw [hz, Functor.map_zero]

def stalkResolutionAugmentation (x : X) (A : SheafCategory R X) :
    (CochainComplex.single₀ (ModuleCat.{u} R)).obj
      ((godementStalkFunctor R X x).obj A) ⟶ stalkResolutionComplex R X x A :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(godementStalkFunctor R X x).map ((augmentation R X).app A),
      stalkResolutionAugmentation_zero_condition R X x A⟩

@[simp] lemma stalkResolutionAugmentation_f_zero (x : X) (A : SheafCategory R X) :
    (stalkResolutionAugmentation R X x A).f 0 =
      (godementStalkFunctor R X x).map ((augmentation R X).app A) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

@[simp] lemma stalkResolutionAugmentation_f_succ (x : X) (A : SheafCategory R X) (n : ℕ) :
    (stalkResolutionAugmentation R X x A).f (n+1) = 0 := by
  exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ (n+1)
    (by omega)).eq_zero_of_src _

lemma stalkResolutionAugmentation_retraction (x : X) (A : SheafCategory R X) :
    stalkResolutionAugmentation R X x A ≫ stalkResolutionRetraction R X x A = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    simp only [comp_f, id_f, stalkResolutionAugmentation_f_zero,
      stalkResolutionRetraction_f_zero]
    exact stalkDegree_augmentation_retraction R X x A 0
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ (n+1)
      (by omega)).eq_of_src _ _

def stalkResolutionHomotopyComponent (x : X) (A : SheafCategory R X) (i j : ℕ) :
    (stalkResolutionComplex R X x A).X i ⟶ (stalkResolutionComplex R X x A).X j :=
  if h : i = j+1 then
    eqToHom (congrArg (stalkResolutionComplex R X x A).X h) ≫
      stalkResolutionContractionStep R X x A j
  else 0

@[simp] lemma stalkResolutionHomotopyComponent_succ (x : X) (A : SheafCategory R X) (j : ℕ) :
    stalkResolutionHomotopyComponent R X x A (j+1) j =
      stalkResolutionContractionStep R X x A j := by
  simp [stalkResolutionHomotopyComponent]

lemma stalkContraction_identity_zero (x : X) (A : SheafCategory R X) :
    (stalkResolutionComplex R X x A).d 0 1 ≫ stalkResolutionContractionStep R X x A 0 +
      (stalkResolutionRetraction R X x A ≫ stalkResolutionAugmentation R X x A).f 0 =
      𝟙 _ := by
  change stalkDegreeDifferential R X x A 0 ≫ stalkContractionStep R X x A 0 +
    stalkDegreeRetraction R X x A 0 ≫ stalkDegreeAugmentation R X x A 0 = 𝟙 _
  exact (congrArg (fun (f : stalkDegreeObject R X x A 0 ⟶
      stalkDegreeObject R X x A 0) => f +
        stalkDegreeRetraction R X x A 0 ≫ stalkDegreeAugmentation R X x A 0)
    (stalkContractionStep_right R X x A 0)).trans
      ((add_comm _ _).trans (stalkDegree_splitting_identity_canonical R X x A 0))

def stalkResolutionContraction (x : X) (A : SheafCategory R X) :
    Homotopy (𝟙 (stalkResolutionComplex R X x A))
      (stalkResolutionRetraction R X x A ≫ stalkResolutionAugmentation R X x A) where
  hom := stalkResolutionHomotopyComponent R X x A
  zero i j hij := by
    have hne : i ≠ j+1 := by simpa only [ComplexShape.up_Rel, eq_comm] using hij
    simp [stalkResolutionHomotopyComponent, hne]
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by simp),
        prevD_eq_zero _ 0 (by simp)]
      simp only [id_f, stalkResolutionHomotopyComponent_succ, add_zero]
      exact (stalkContraction_identity_zero R X x A).symm
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (n+1) (n+1+1) by simp),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) by simp)]
      simp only [id_f, stalkResolutionHomotopyComponent_succ, comp_f,
        stalkResolutionRetraction_f_succ, zero_comp, add_zero,
        stalkResolutionComplex_d]
      change 𝟙 (stalkDegreeObject R X x A (n+1)) =
        stalkDegreeDifferential R X x A (n+1) ≫ stalkContractionStep R X x A (n+1) +
          stalkContractionStep R X x A n ≫ stalkDegreeDifferential R X x A n
      exact (stalkContraction_identity_succ R X x A n).symm

end CodexAIGC.MixedHodge.NativeGodement



