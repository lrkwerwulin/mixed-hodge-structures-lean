import CodexAIGCPureAbelian
import CodexAIGCMixedAbelian
import Mathlib.CategoryTheory.Linear.Basic

/-! Actual Q-linear pure and mixed Hodge categories. Scalar multiplication
is induced by scalar multiplication of the underlying rational linear map. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

namespace PureHodgeMorphism
variable {k : ℤ} {H : PureHodgeStructure V k} {G : PureHodgeStructure U k}

instance : SMul ℚ (PureHodgeMorphism H G) where
  smul q f := {
    linear := q • f.linear
    preserves := by
      intro p
      rintro y ⟨x,hx,rfl⟩
      rw [LinearMap.baseChange_smul,LinearMap.smul_apply]
      exact (G.hodge.step p).smul_mem q (f.preserves p ⟨x,hx,rfl⟩) }

@[simp] theorem linear_rat_smul (q : ℚ) (f : PureHodgeMorphism H G) :
    (q • f).linear=q • f.linear := rfl

def linearAddHom : PureHodgeMorphism H G →+ (V →ₗ[ℚ] U) where
  toFun := PureHodgeMorphism.linear
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℚ (PureHodgeMorphism H G) :=
  Function.Injective.module ℚ linearAddHom
    (fun _ _ h => PureHodgeMorphism.linear_ext h) (fun _ _ => rfl)

def linearHom : PureHodgeMorphism H G →ₗ[ℚ] (V →ₗ[ℚ] U) where
  toFun := PureHodgeMorphism.linear
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PureHodgeMorphism

namespace MixedHodgeMorphism
variable {H : MixedHodgeStructure V} {G : MixedHodgeStructure U}

instance : SMul ℚ (MixedHodgeMorphism H G) where
  smul q f := {
    linear := q • f.linear
    weight_preserves := by
      intro n
      rintro y ⟨x,hx,rfl⟩
      exact (G.weight.step n).smul_mem q (f.weight_preserves n ⟨x,hx,rfl⟩)
    hodge_preserves := by
      intro p
      rintro y ⟨x,hx,rfl⟩
      rw [LinearMap.baseChange_smul,LinearMap.smul_apply]
      exact (G.hodge.step p).smul_mem q (f.hodge_preserves p ⟨x,hx,rfl⟩) }

@[simp] theorem linear_rat_smul (q : ℚ) (f : MixedHodgeMorphism H G) :
    (q • f).linear=q • f.linear := rfl

def linearAddHom : MixedHodgeMorphism H G →+ (V →ₗ[ℚ] U) where
  toFun := MixedHodgeMorphism.linear
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℚ (MixedHodgeMorphism H G) :=
  Function.Injective.module ℚ linearAddHom
    (fun _ _ h => MixedHodgeMorphism.linear_ext h) (fun _ _ => rfl)

def linearHom : MixedHodgeMorphism H G →ₗ[ℚ] (V →ₗ[ℚ] U) where
  toFun := MixedHodgeMorphism.linear
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end MixedHodgeMorphism

instance (k : ℤ) : Linear ℚ (PureHodgeCat.{u} k) where
  homModule X Y := inferInstanceAs (Module ℚ (PureHodgeMorphism X.hodge Y.hodge))
  smul_comp X Y Z r f g := by
    apply PureHodgeMorphism.linear_ext
    exact LinearMap.comp_smul g.linear r f.linear
  comp_smul X Y Z f r g := by
    apply PureHodgeMorphism.linear_ext
    exact LinearMap.smul_comp r g.linear f.linear

instance : Linear ℚ MixedHodgeCat.{u} where
  homModule X Y := inferInstanceAs (Module ℚ (MixedHodgeMorphism X.hodge Y.hodge))
  smul_comp X Y Z r f g := by
    apply MixedHodgeMorphism.linear_ext
    exact LinearMap.comp_smul g.linear r f.linear
  comp_smul X Y Z f r g := by
    apply MixedHodgeMorphism.linear_ext
    exact LinearMap.smul_comp r g.linear f.linear

end CodexAIGC.MixedHodge
