import CodexAIGCRealHodgeWeightPure
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic

noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory

namespace RealHodgeMorphism
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  {H : RealHodgeStructure V} {G : RealHodgeStructure U}

theorem linear_ext {f g : RealHodgeMorphism H G} (h : f.linear=g.linear) : f=g := by
  cases f; cases g; cases h; rfl

end RealHodgeMorphism

structure RealHodgeCat where
  carrier : ModuleCat.{u} ℝ
  [finite : FiniteDimensional ℝ carrier]
  hodge : RealHodgeStructure carrier
attribute [instance] RealHodgeCat.finite

namespace RealHodgeCat
instance : Category RealHodgeCat.{u} where
  Hom X Y := RealHodgeMorphism X.hodge Y.hodge
  id X := RealHodgeMorphism.id X.hodge
  comp f g := RealHodgeMorphism.comp g f
  id_comp f := by apply RealHodgeMorphism.linear_ext; ext x; rfl
  comp_id f := by apply RealHodgeMorphism.linear_ext; ext x; rfl
  assoc f g h := by apply RealHodgeMorphism.linear_ext; ext x; rfl

def forget : RealHodgeCat.{u} ⥤ ModuleCat.{u} ℝ where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.linear
instance : forget.Faithful where
  map_injective := by
    intro X Y f g h
    apply RealHodgeMorphism.linear_ext
    exact congrArg (fun (a : X.carrier ⟶ Y.carrier) => a.hom) h
end RealHodgeCat
namespace RealHodgeMorphism

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
  {H : RealHodgeStructure V} {H' : RealHodgeStructure V'}

instance : Zero (RealHodgeMorphism H H') where
  zero := { linear := 0, preserves := by intro i; simp }

instance : Add (RealHodgeMorphism H H') where
  add f g := {
    linear := f.linear + g.linear
    preserves := by
      intro i
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_add, LinearMap.add_apply]
      exact (H'.component i).add_mem (f.preserves i ⟨x,hx,rfl⟩) (g.preserves i ⟨x,hx,rfl⟩)
  }

instance : Neg (RealHodgeMorphism H H') where
  neg f := {
    linear := -f.linear
    preserves := by
      intro i
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_neg, LinearMap.neg_apply]
      exact (H'.component i).neg_mem (f.preserves i ⟨x,hx,rfl⟩)
  }

instance : Sub (RealHodgeMorphism H H') where
  sub f g := {
    linear := f.linear - g.linear
    preserves := by
      intro i
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_sub, LinearMap.sub_apply]
      exact (H'.component i).sub_mem (f.preserves i ⟨x,hx,rfl⟩) (g.preserves i ⟨x,hx,rfl⟩)
  }

instance : SMul ℕ (RealHodgeMorphism H H') where
  smul n f := {
    linear := n • f.linear
    preserves := by
      intro i
      rintro y ⟨x, hx, rfl⟩
      have heq : (n • f.linear).baseChange ℂ = n • f.linear.baseChange ℂ :=
        map_nsmul (LinearMap.baseChangeHom ℝ ℂ V V') n f.linear
      rw [heq]
      exact (H'.component i).nsmul_mem (f.preserves i ⟨x,hx,rfl⟩) n
  }

instance : SMul ℤ (RealHodgeMorphism H H') where
  smul n f := {
    linear := n • f.linear
    preserves := by
      intro i
      rintro y ⟨x, hx, rfl⟩
      have heq : (n • f.linear).baseChange ℂ = n • f.linear.baseChange ℂ :=
        map_zsmul (LinearMap.baseChangeHom ℝ ℂ V V') n f.linear
      rw [heq]
      exact (H'.component i).toAddSubgroup.zsmul_mem (f.preserves i ⟨x,hx,rfl⟩) n
  }

instance : AddCommGroup (RealHodgeMorphism H H') :=
  Function.Injective.addCommGroup RealHodgeMorphism.linear
    (fun _ _ h => linear_ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem linear_zero : (0 : RealHodgeMorphism H H').linear = 0 := rfl
@[simp] theorem linear_add (f g : RealHodgeMorphism H H') :
    (f + g).linear = f.linear + g.linear := rfl

end RealHodgeMorphism

namespace RealHodgeMorphism
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  {H : RealHodgeStructure V} {G : RealHodgeStructure U}
instance : SMul ℝ (RealHodgeMorphism H G) where
  smul r f := {
    linear := r • f.linear
    preserves := by
      intro i
      rintro y ⟨x,hx,rfl⟩
      rw [LinearMap.baseChange_smul,LinearMap.smul_apply]
      exact (G.component i).smul_mem r (f.preserves i ⟨x,hx,rfl⟩) }
def linearAddHom : RealHodgeMorphism H G →+ (V →ₗ[ℝ] U) where
  toFun := RealHodgeMorphism.linear
  map_zero' := rfl
  map_add' _ _ := rfl
instance : Module ℝ (RealHodgeMorphism H G) :=
  Function.Injective.module ℝ linearAddHom
    (fun _ _ h => linear_ext h) (fun _ _ => rfl)
def linearHom : RealHodgeMorphism H G →ₗ[ℝ] (V →ₗ[ℝ] U) where
  toFun := RealHodgeMorphism.linear
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end RealHodgeMorphism

namespace RealHodgeCat
instance : Preadditive RealHodgeCat.{u} where
  homGroup X Y := inferInstanceAs (AddCommGroup (RealHodgeMorphism X.hodge Y.hodge))
  add_comp := by
    intro X Y Z f g h
    apply RealHodgeMorphism.linear_ext
    ext x
    exact h.linear.map_add (f.linear x) (g.linear x)
  comp_add := by
    intro X Y Z f g h
    apply RealHodgeMorphism.linear_ext
    ext x
    rfl
instance : Linear ℝ RealHodgeCat.{u} where
  homModule X Y := inferInstanceAs (Module ℝ (RealHodgeMorphism X.hodge Y.hodge))
  smul_comp X Y Z r f g := by
    apply RealHodgeMorphism.linear_ext
    exact LinearMap.comp_smul g.linear r f.linear
  comp_smul X Y Z f r g := by
    apply RealHodgeMorphism.linear_ext
    exact LinearMap.smul_comp r g.linear f.linear
end RealHodgeCat
end CodexAIGC.MixedHodge