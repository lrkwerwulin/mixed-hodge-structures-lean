import CodexAIGCNativeGodementAdditiveFunctors
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Single

/-! Genuine iterated quotient functors construct the actual
functorial native Godement cochain complex and its degree-zero augmentation.
Its square-zero law is the actual cokernel condition in every degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def quotientIterFunctor : ℕ → SheafCategory R X ⥤ SheafCategory R X
  | 0 => 𝟭 _
  | n+1 => quotientIterFunctor n ⋙ quotientFunctor R X

instance quotientIterFunctor_additive (n : ℕ) : (quotientIterFunctor R X n).Additive := by
  induction n with
  | zero => change (𝟭 (SheafCategory R X)).Additive; infer_instance
  | succ n ih =>
    change (quotientIterFunctor R X n ⋙ quotientFunctor R X).Additive
    letI := ih
    infer_instance

def degreeFunctor (n : ℕ) : SheafCategory R X ⥤ SheafCategory R X :=
  quotientIterFunctor R X n ⋙ degreeZeroFunctor R X

instance degreeFunctor_additive (n : ℕ) : (degreeFunctor R X n).Additive := by
  unfold degreeFunctor
  infer_instance

def differential (n : ℕ) : degreeFunctor R X n ⟶ degreeFunctor R X (n+1) where
  app A := (quotientProjection R X).app ((quotientIterFunctor R X n).obj A) ≫
    (augmentation R X).app ((quotientIterFunctor R X (n+1)).obj A)
  naturality A B f := by
    change (degreeZeroFunctor R X).map ((quotientIterFunctor R X n).map f) ≫
      ((quotientProjection R X).app ((quotientIterFunctor R X n).obj B) ≫
        (augmentation R X).app ((quotientFunctor R X).obj
          ((quotientIterFunctor R X n).obj B))) =
      ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A) ≫
        (augmentation R X).app ((quotientFunctor R X).obj
          ((quotientIterFunctor R X n).obj A))) ≫
      (degreeZeroFunctor R X).map ((quotientFunctor R X).map
        ((quotientIterFunctor R X n).map f))
    have h := (augmentation R X).naturality
      ((quotientFunctor R X).map ((quotientIterFunctor R X n).map f))
    dsimp only [Functor.id_map] at h
    rw [← Category.assoc, (quotientProjection R X).naturality,
      Category.assoc, h, Category.assoc]

lemma differential_squared (n : ℕ) : differential R X n ≫ differential R X (n+1) = 0 := by
  apply NatTrans.ext
  funext A
  have hz : (augmentation R X).app ((quotientIterFunctor R X (n+1)).obj A) ≫
      (quotientProjection R X).app ((quotientIterFunctor R X (n+1)).obj A) = 0 :=
    NatTrans.congr_app (cokernel.condition (augmentation R X)) _
  change ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A) ≫
    (augmentation R X).app ((quotientIterFunctor R X (n+1)).obj A)) ≫
      ((quotientProjection R X).app ((quotientIterFunctor R X (n+1)).obj A) ≫
        (augmentation R X).app ((quotientIterFunctor R X (n+1+1)).obj A)) = 0
  calc
    _ = (quotientProjection R X).app ((quotientIterFunctor R X n).obj A) ≫
      ((augmentation R X).app ((quotientIterFunctor R X (n+1)).obj A) ≫
        (quotientProjection R X).app ((quotientIterFunctor R X (n+1)).obj A)) ≫
      (augmentation R X).app ((quotientIterFunctor R X (n+1+1)).obj A) := by
        simp only [Category.assoc]
    _ = 0 := by
      dsimp only [quotientIterFunctor, Functor.comp_obj, Functor.id_obj] at hz ⊢
      rw [hz, zero_comp, comp_zero]

def endofunctorComplex : CochainComplex (SheafCategory R X ⥤ SheafCategory R X) ℕ :=
  CochainComplex.of (degreeFunctor R X) (differential R X) (differential_squared R X)

def resolutionFunctor : SheafCategory R X ⥤ CochainComplex (SheafCategory R X) ℕ :=
  (endofunctorComplex R X).asFunctor

@[simp] lemma resolutionFunctor_X (A : SheafCategory R X) (n : ℕ) :
    ((resolutionFunctor R X).obj A).X n = (degreeFunctor R X n).obj A := rfl

@[simp] lemma resolutionFunctor_d (A : SheafCategory R X) (n : ℕ) :
    ((resolutionFunctor R X).obj A).d n (n + 1) = (differential R X n).app A := by
  simp [resolutionFunctor, HomologicalComplex.asFunctor, endofunctorComplex, CochainComplex.of.d]
def resolutionAugmentation (A : SheafCategory R X) :
    (CochainComplex.single₀ (SheafCategory R X)).obj A ⟶ (resolutionFunctor R X).obj A :=
  (CochainComplex.fromSingle₀Equiv _ A).symm
    ⟨(augmentation R X).app A, by
      change (augmentation R X).app A ≫ ((quotientProjection R X).app A ≫
        (augmentation R X).app ((quotientFunctor R X).obj A)) = 0
      rw [← Category.assoc]
      have hz := NatTrans.congr_app (cokernel.condition (augmentation R X)) A
      change (augmentation R X).app A ≫ (quotientProjection R X).app A = 0 at hz
      rw [hz, zero_comp]⟩

end CodexAIGC.MixedHodge.NativeGodement
