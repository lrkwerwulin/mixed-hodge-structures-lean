import CodexAIGCNativeGodementResolutionExactFunctor
import CodexAIGCNativeGodementIntegerStalkHomotopy

/-! Actual: genuine functors of stalk complexes and their
natural augmented deformation retraction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def stalkResolutionFunctor (x : X) :
    SheafCategory R X ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  resolutionFunctor R X ⋙
    (godementStalkFunctor R X x).mapHomologicalComplex (.up ℕ)

def stalkSingleFunctor (x : X) :
    SheafCategory R X ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  godementStalkFunctor R X x ⋙ CochainComplex.single₀ (ModuleCat.{u} R)

instance stalkResolutionFunctor_additive (x : X) :
    (stalkResolutionFunctor R X x).Additive := by
  unfold stalkResolutionFunctor
  infer_instance

instance stalkSingleFunctor_additive (x : X) : (stalkSingleFunctor R X x).Additive := by
  unfold stalkSingleFunctor
  infer_instance

def stalkResolutionMap (x : X) {A B : SheafCategory R X} (f : A ⟶ B) :
    stalkResolutionComplex R X x A ⟶ stalkResolutionComplex R X x B :=
  (stalkResolutionFunctor R X x).map f

def stalkResolutionRetractionNat (x : X) :
    stalkResolutionFunctor R X x ⟶ stalkSingleFunctor R X x where
  app A := stalkResolutionRetraction R X x A
  naturality _ _ f := stalkResolutionRetraction_naturality R X x f

def stalkResolutionAugmentationNat (x : X) :
    stalkSingleFunctor R X x ⟶ stalkResolutionFunctor R X x where
  app A := stalkResolutionAugmentation R X x A
  naturality A B f := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
      simp only [comp_f,
        stalkResolutionAugmentation_f_zero]
      change (godementStalkFunctor R X x).map f ≫
          (godementStalkFunctor R X x).map ((augmentation R X).app B) =
        (godementStalkFunctor R X x).map ((augmentation R X).app A) ≫
          (godementStalkFunctor R X x).map ((degreeZeroFunctor R X).map f)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg ((godementStalkFunctor R X x).map)
        ((augmentation R X).naturality f)
    | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ (n+1)
        (by omega)).eq_of_src _ _

lemma stalkResolutionAugmentationNat_retraction (x : X) :
    stalkResolutionAugmentationNat R X x ≫ stalkResolutionRetractionNat R X x = 𝟙 _ := by
  apply NatTrans.ext
  funext A
  exact stalkResolutionAugmentation_retraction R X x A

def integerStalkResolutionFunctor (x : X) :
    SheafCategory R X ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  stalkResolutionFunctor R X x ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)

def integerStalkSingleFunctor (x : X) :
    SheafCategory R X ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  stalkSingleFunctor R X x ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)

instance integerStalkResolutionFunctor_additive (x : X) :
    (integerStalkResolutionFunctor R X x).Additive := by
  unfold integerStalkResolutionFunctor
  infer_instance

instance integerStalkSingleFunctor_additive (x : X) :
    (integerStalkSingleFunctor R X x).Additive := by
  unfold integerStalkSingleFunctor
  infer_instance

def integerStalkResolutionAugmentationNat (x : X) :
    integerStalkSingleFunctor R X x ⟶ integerStalkResolutionFunctor R X x :=
  Functor.whiskerRight (stalkResolutionAugmentationNat R X x)
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R))

def integerStalkResolutionRetractionNat (x : X) :
    integerStalkResolutionFunctor R X x ⟶ integerStalkSingleFunctor R X x :=
  Functor.whiskerRight (stalkResolutionRetractionNat R X x)
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R))

def integerStalkResolutionMap (x : X) {A B : SheafCategory R X} (f : A ⟶ B) :
    integerStalkResolutionComplex R X x A ⟶ integerStalkResolutionComplex R X x B :=
  (integerStalkResolutionFunctor R X x).map f

end CodexAIGC.MixedHodge.NativeGodement



