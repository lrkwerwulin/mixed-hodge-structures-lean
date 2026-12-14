import CodexAIGCMixedRigidity
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-! Actual linear Hom as the internal Hom of the rational mixed Hodge category. -/
noncomputable section
universe u
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification
section Currying
variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] [FiniteDimensional ℚ T] in
theorem complexification_curry_apply (f : V ⊗[ℚ] U →ₗ[ℚ] T) (x : Carrier V) (y : Carrier U) :
    homComplexification ((TensorProduct.curry f).baseChange ℂ x) y =
      f.baseChange ℂ (tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hz]
  | tmul z v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y t hy ht => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (·+·) hy ht
    | tmul w a =>
      simp [homComplexification_tmul, TensorProduct.curry_apply,
        tensorComplexificationEquiv_symm_tmul, TensorProduct.smul_tmul']

namespace MixedHodgeMorphism
variable {H : MixedHodgeStructure V} {G : MixedHodgeStructure U} {J : MixedHodgeStructure T}

/-- Actual tensor currying preserves W and F by their established shift characterizations. -/
def curry (f : MixedHodgeMorphism (H.tensor G) J) : MixedHodgeMorphism H (G.hom J) where
  linear := TensorProduct.curry f.linear
  weight_preserves := by
    intro r y hy
    obtain ⟨x,hx,rfl⟩ := hy
    apply (G.hom_weight_step_iff J r _).mpr
    intro s z hz
    have ht : x ⊗ₜ[ℚ] z ∈ (H.tensor G).weight.step (s+r) := by
      rw [MixedHodgeStructure.tensor_weight_step]
      apply (le_iSup (fun i : ℤ => tensorSubspace (H.weight.step i) (G.weight.step (s+r-i))) r)
      refine ⟨(⟨x,hx⟩ ⊗ₜ[ℚ] ⟨z, by simpa using hz⟩),rfl⟩
    exact f.weight_preserves (s+r) ⟨x ⊗ₜ[ℚ] z, ht,rfl⟩
  hodge_preserves := by
    intro r y hy
    obtain ⟨x,hx,rfl⟩ := hy
    apply (G.hom_hodge_step_iff J r _).mpr
    intro s z hz
    rw [complexification_curry_apply]
    apply f.hodge_preserves (s+r)
    refine ⟨tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] z),?_,rfl⟩
    rw [MixedHodgeStructure.tensor_hodge_step]
    refine ⟨x ⊗ₜ[ℂ] z,?_,rfl⟩
    apply (le_iSup (fun i : ℤ => tensorSubspace (H.hodge.step i) (G.hodge.step (s+r-i))) r)
    refine ⟨(⟨x,hx⟩ ⊗ₜ[ℂ] ⟨z, by simpa using hz⟩),rfl⟩

/-- Actual uncurrying uses the already verified mixed Hom evaluation morphism. -/
def uncurry (f : MixedHodgeMorphism H (G.hom J)) : MixedHodgeMorphism (H.tensor G) J :=
  (G.homEvaluation J).comp (f.tensor (id G))

@[simp] theorem curry_linear (f : MixedHodgeMorphism (H.tensor G) J) :
    (curry f).linear = TensorProduct.curry f.linear := rfl

@[simp] theorem uncurry_linear (f : MixedHodgeMorphism H (G.hom J)) :
    (uncurry f).linear = TensorProduct.lift f.linear := by
  ext x y
  rfl

@[simp] theorem curry_apply (f : MixedHodgeMorphism (H.tensor G) J) (x : V) (y : U) :
    (curry f).linear x y = f.linear (x ⊗ₜ[ℚ] y) := rfl

@[simp] theorem uncurry_tmul (f : MixedHodgeMorphism H (G.hom J)) (x : V) (y : U) :
    (uncurry f).linear (x ⊗ₜ[ℚ] y) = f.linear x y := rfl

@[simp] theorem uncurry_curry (f : MixedHodgeMorphism (H.tensor G) J) : uncurry (curry f) = f := by
  apply linear_ext
  ext x y
  rfl

@[simp] theorem curry_uncurry (f : MixedHodgeMorphism H (G.hom J)) : curry (uncurry f) = f := by
  apply linear_ext
  ext x y
  rfl

/-- The actual tensor-Hom equivalence of mixed Hodge morphisms. -/
def tensorHomEquiv (H : MixedHodgeStructure V) (G : MixedHodgeStructure U) (J : MixedHodgeStructure T) :
    MixedHodgeMorphism (H.tensor G) J ≃ MixedHodgeMorphism H (G.hom J) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry
end MixedHodgeMorphism
end Currying


namespace MixedHodgeCat
open CategoryTheory

/-- Actual linear-map carrier and the established mixed Hom shift filtrations. -/
def internalHomObject (X Y : MixedHodgeCat.{u}) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (X.carrier →ₗ[ℚ] Y.carrier)
  hodge := X.hodge.hom Y.hodge

def internalHomFunctor (X : MixedHodgeCat.{u}) : MixedHodgeCat.{u} ⥤ MixedHodgeCat.{u} where
  obj := internalHomObject X
  map f := MixedHodgeMorphism.homMap (MixedHodgeMorphism.id X.hodge) f
  map_id Y := by
    apply mixedHodgeMorphism_ext
    ext f x
    rfl
  map_comp f g := by
    apply mixedHodgeMorphism_ext
    ext h x
    rfl

/-- The tensor-left adjunction uses the actual tensor currying equivalence and symmetry. -/
def tensorLeftHomEquiv (X Y Z : MixedHodgeCat.{u}) :
    (tensorObject X Y ⟶ Z) ≃ (Y ⟶ internalHomObject X Z) where
  toFun f := MixedHodgeMorphism.curry (f.comp (MixedHodgeMorphism.tensorComm Y.hodge X.hodge))
  invFun f := (MixedHodgeMorphism.uncurry f).comp (MixedHodgeMorphism.tensorComm X.hodge Y.hodge)
  left_inv f := by
    apply mixedHodgeMorphism_ext
    dsimp [tensorObject]
    ext x y
    rfl
  right_inv f := by
    apply mixedHodgeMorphism_ext
    dsimp [internalHomObject]
    ext y x
    rfl

@[simp] theorem tensorLeftHomEquiv_apply (X Y Z : MixedHodgeCat.{u})
    (f : tensorObject X Y ⟶ Z) (y : Y.carrier) (x : X.carrier) :
    (fun h : X.carrier →ₗ[ℚ] Z.carrier => h x) ((tensorLeftHomEquiv X Y Z f).linear y) =
      f.linear (x ⊗ₜ[ℚ] y) := rfl

@[simp] theorem tensorLeftHomEquiv_symm_tmul (X Y Z : MixedHodgeCat.{u})
    (f : Y ⟶ internalHomObject X Z) (x : X.carrier) (y : Y.carrier) :
    ((tensorLeftHomEquiv X Y Z).symm f).linear (x ⊗ₜ[ℚ] y) =
      (fun h : X.carrier →ₗ[ℚ] Z.carrier => h x) (f.linear y) := rfl

/-- The right adjoint is the actual linear Hom functor; both naturality laws are proved. -/
def actualTensorHomAdjunction (X : MixedHodgeCat.{u}) :
    MonoidalCategory.tensorLeft X ⊣ internalHomFunctor X := Adjunction.mkOfHomEquiv {
  homEquiv := tensorLeftHomEquiv X
  homEquiv_naturality_left_symm := by
    intro Y' Y Z f g
    apply mixedHodgeMorphism_ext
    change ((tensorLeftHomEquiv X Y' Z).symm (g.comp f)).linear =
      (((tensorLeftHomEquiv X Y Z).symm g).comp ((MixedHodgeMorphism.id X.hodge).tensor f)).linear
    dsimp [tensorObject]
    ext x y
    rfl
  homEquiv_naturality_right := by
    intro Y Z Z' f g
    apply mixedHodgeMorphism_ext
    change (tensorLeftHomEquiv X Y Z' (g.comp f)).linear =
      ((MixedHodgeMorphism.homMap (MixedHodgeMorphism.id X.hodge) g).comp
        (tensorLeftHomEquiv X Y Z f)).linear
    dsimp [internalHomObject]
    ext y x
    rfl }

instance mixedClosed (X : MixedHodgeCat.{u}) : Closed X where
  rightAdj := internalHomFunctor X
  adj := actualTensorHomAdjunction X

/-- The categorical counit is precisely the previously verified actual Hom evaluation. -/
theorem actualTensorHom_counit (X Y : MixedHodgeCat.{u}) :
    (actualTensorHomAdjunction X).counit.app Y =
      (X.hodge.homEvaluation Y.hodge).comp
        (MixedHodgeMorphism.tensorComm X.hodge (X.hodge.hom Y.hodge)) := by
  apply mixedHodgeMorphism_ext
  change ((tensorLeftHomEquiv X (internalHomObject X Y) Y).symm
    (MixedHodgeMorphism.id (X.hodge.hom Y.hodge))).linear = _
  dsimp [tensorObject, internalHomObject]
  ext x f
  rfl

instance mixedMonoidalClosed : MonoidalClosed MixedHodgeCat.{u} where
  closed := mixedClosed

/-- The chosen categorical internal Hom is definitionally the actual rational Hom. -/
theorem categorical_internalHom_eq (X Y : MixedHodgeCat.{u}) :
    (CategoryTheory.ihom X).obj Y = internalHomObject X Y := rfl

/-- The categorical Hom retains the proved rational weight-shift formula. -/
theorem internalHom_weight_step_iff (X Y : MixedHodgeCat.{u}) (r : ℤ)
    (f : X.carrier →ₗ[ℚ] Y.carrier) :
    f ∈ (internalHomObject X Y).hodge.weight.step r ↔ ∀ s x, x ∈ X.hodge.weight.step s →
      f x ∈ Y.hodge.weight.step (s+r) := X.hodge.hom_weight_step_iff Y.hodge r f

/-- The categorical Hom retains the proved actual complex Hodge-shift formula. -/
theorem internalHom_hodge_step_iff (X Y : MixedHodgeCat.{u}) (r : ℤ)
    (f : Carrier (X.carrier →ₗ[ℚ] Y.carrier)) :
    f ∈ (internalHomObject X Y).hodge.hodge.step r ↔ ∀ s x, x ∈ X.hodge.hodge.step s →
      homComplexification f x ∈ Y.hodge.hodge.step (s+r) := X.hodge.hom_hodge_step_iff Y.hodge r f
end MixedHodgeCat

end CodexAIGC.MixedHodge
