import CodexAIGCRealHodgeSymmetricCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-! Actual linear Hom as the internal Hom of the real Hodge category. -/
noncomputable section
universe u
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open RealComplexification
section Currying
variable {V U T : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ T] in
theorem real_complexification_curry_apply (f : V ⊗[ℝ] U →ₗ[ℝ] T) (x : Carrier V) (y : Carrier U) :
    RealComplexification.homComplexification ((TensorProduct.curry f).baseChange ℂ x) y =
      f.baseChange ℂ (RealComplexification.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hz]
  | tmul z v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y t hy ht => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (·+·) hy ht
    | tmul w a =>
      simp [TensorProduct.curry_apply,
        TensorProduct.smul_tmul']

namespace RealHodgeMorphism
variable {H : RealHodgeStructure V} {G : RealHodgeStructure U} {J : RealHodgeStructure T}

/-- Actual tensor currying preserves the actual Hodge components. -/
def curry (f : RealHodgeMorphism (H.tensor G) J) : RealHodgeMorphism H (G.hom J) where
  linear := TensorProduct.curry f.linear
  preserves := by
    intro d y hy
    obtain ⟨x,hx,rfl⟩ := hy
    apply (G.hom_component_iff J d _).mpr
    intro i z hz
    rw [real_complexification_curry_apply]
    exact f.preserves (d.1+i.1,d.2+i.2)
      ⟨RealComplexification.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] z),
        H.tensor_component_tmul G d i hx hz,rfl⟩
/-- Actual uncurrying uses the already verified mixed Hom evaluation morphism. -/
def uncurry (f : RealHodgeMorphism H (G.hom J)) : RealHodgeMorphism (H.tensor G) J :=
  (G.homEvaluation J).comp (f.tensor (id G))

@[simp] theorem curry_linear (f : RealHodgeMorphism (H.tensor G) J) :
    (curry f).linear = TensorProduct.curry f.linear := rfl

@[simp] theorem uncurry_linear (f : RealHodgeMorphism H (G.hom J)) :
    (uncurry f).linear = TensorProduct.lift f.linear := by
  ext x y
  rfl

@[simp] theorem curry_apply (f : RealHodgeMorphism (H.tensor G) J) (x : V) (y : U) :
    (curry f).linear x y = f.linear (x ⊗ₜ[ℝ] y) := rfl

@[simp] theorem uncurry_tmul (f : RealHodgeMorphism H (G.hom J)) (x : V) (y : U) :
    (uncurry f).linear (x ⊗ₜ[ℝ] y) = f.linear x y := rfl

@[simp] theorem uncurry_curry (f : RealHodgeMorphism (H.tensor G) J) : uncurry (curry f) = f := by
  apply linear_ext
  ext x y
  rfl

@[simp] theorem curry_uncurry (f : RealHodgeMorphism H (G.hom J)) : curry (uncurry f) = f := by
  apply linear_ext
  ext x y
  rfl

/-- The actual tensor-Hom equivalence of real Hodge morphisms. -/
def tensorHomEquiv (H : RealHodgeStructure V) (G : RealHodgeStructure U) (J : RealHodgeStructure T) :
    RealHodgeMorphism (H.tensor G) J ≃ RealHodgeMorphism H (G.hom J) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry
end RealHodgeMorphism
end Currying


namespace RealHodgeCat
open CategoryTheory

/-- Actual linear-map carrier and the established real Hom components. -/
def internalHomObject (X Y : RealHodgeCat.{u}) : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (X.carrier →ₗ[ℝ] Y.carrier)
  hodge := X.hodge.hom Y.hodge

def internalHomFunctor (X : RealHodgeCat.{u}) : RealHodgeCat.{u} ⥤ RealHodgeCat.{u} where
  obj := internalHomObject X
  map f := RealHodgeMorphism.homMap (RealHodgeMorphism.id X.hodge) f
  map_id Y := by
    apply RealHodgeMorphism.linear_ext
    ext f x
    rfl
  map_comp f g := by
    apply RealHodgeMorphism.linear_ext
    ext h x
    rfl

/-- The tensor-left adjunction uses the actual tensor currying equivalence and symmetry. -/
def tensorLeftHomEquiv (X Y Z : RealHodgeCat.{u}) :
    (tensorObject X Y ⟶ Z) ≃ (Y ⟶ internalHomObject X Z) where
  toFun f := RealHodgeMorphism.curry (f.comp (RealHodgeMorphism.tensorComm Y.hodge X.hodge))
  invFun f := (RealHodgeMorphism.uncurry f).comp (RealHodgeMorphism.tensorComm X.hodge Y.hodge)
  left_inv f := by
    apply RealHodgeMorphism.linear_ext
    dsimp [tensorObject]
    ext x y
    rfl
  right_inv f := by
    apply RealHodgeMorphism.linear_ext
    dsimp [internalHomObject]
    ext y x
    rfl

@[simp] theorem tensorLeftHomEquiv_apply (X Y Z : RealHodgeCat.{u})
    (f : tensorObject X Y ⟶ Z) (y : Y.carrier) (x : X.carrier) :
    (fun h : X.carrier →ₗ[ℝ] Z.carrier => h x) ((tensorLeftHomEquiv X Y Z f).linear y) =
      f.linear (x ⊗ₜ[ℝ] y) := rfl

@[simp] theorem tensorLeftHomEquiv_symm_tmul (X Y Z : RealHodgeCat.{u})
    (f : Y ⟶ internalHomObject X Z) (x : X.carrier) (y : Y.carrier) :
    ((tensorLeftHomEquiv X Y Z).symm f).linear (x ⊗ₜ[ℝ] y) =
      (fun h : X.carrier →ₗ[ℝ] Z.carrier => h x) (f.linear y) := rfl

/-- The right adjoint is the actual linear Hom functor; both naturality laws are proved. -/
def actualTensorHomAdjunction (X : RealHodgeCat.{u}) :
    MonoidalCategory.tensorLeft X ⊣ internalHomFunctor X := Adjunction.mkOfHomEquiv {
  homEquiv := tensorLeftHomEquiv X
  homEquiv_naturality_left_symm := by
    intro Y' Y Z f g
    apply RealHodgeMorphism.linear_ext
    change ((tensorLeftHomEquiv X Y' Z).symm (g.comp f)).linear =
      (((tensorLeftHomEquiv X Y Z).symm g).comp ((RealHodgeMorphism.id X.hodge).tensor f)).linear
    dsimp [tensorObject]
    ext x y
    rfl
  homEquiv_naturality_right := by
    intro Y Z Z' f g
    apply RealHodgeMorphism.linear_ext
    change (tensorLeftHomEquiv X Y Z' (g.comp f)).linear =
      ((RealHodgeMorphism.homMap (RealHodgeMorphism.id X.hodge) g).comp
        (tensorLeftHomEquiv X Y Z f)).linear
    dsimp [internalHomObject]
    ext y x
    rfl }

instance realClosed (X : RealHodgeCat.{u}) : Closed X where
  rightAdj := internalHomFunctor X
  adj := actualTensorHomAdjunction X

/-- The categorical counit is precisely the previously verified actual Hom evaluation. -/
theorem actualTensorHom_counit (X Y : RealHodgeCat.{u}) :
    (actualTensorHomAdjunction X).counit.app Y =
      (X.hodge.homEvaluation Y.hodge).comp
        (RealHodgeMorphism.tensorComm X.hodge (X.hodge.hom Y.hodge)) := by
  apply RealHodgeMorphism.linear_ext
  change ((tensorLeftHomEquiv X (internalHomObject X Y) Y).symm
    (RealHodgeMorphism.id (X.hodge.hom Y.hodge))).linear = _
  dsimp [tensorObject, internalHomObject]
  ext x f
  rfl

instance realMonoidalClosed : MonoidalClosed RealHodgeCat.{u} where
  closed := realClosed

/-- The chosen categorical internal Hom is definitionally the actual real Hom. -/
theorem categorical_internalHom_eq (X Y : RealHodgeCat.{u}) :
    (CategoryTheory.ihom X).obj Y = internalHomObject X Y := rfl

/-- The categorical Hom retains the proved actual complex Hodge-shift formula. -/
theorem internalHom_hodge_step_iff (X Y : RealHodgeCat.{u}) (r : ℤ)
    (f : Carrier (X.carrier →ₗ[ℝ] Y.carrier)) :
    f ∈ (internalHomObject X Y).hodge.hodge.step r ↔ ∀ s x, x ∈ X.hodge.hodge.step s →
      RealComplexification.homComplexification f x ∈ Y.hodge.hodge.step (s+r) := X.hodge.hom_hodge_step_iff Y.hodge r f
end RealHodgeCat

end CodexAIGC.MixedHodge
