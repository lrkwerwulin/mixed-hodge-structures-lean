import CodexAIGCFieldMixedAbelian
import Mathlib.CategoryTheory.Linear.Basic
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}

instance : SMul K (FieldMixedHodgeMorphism H G) where
  smul q f := {
    linear := q • f.linear
    weight_preserves := by
      intro n
      rintro y ⟨x,hx,rfl⟩
      exact (G.weight.step n).smul_mem q (f.weight_preserves n ⟨x,hx,rfl⟩)
    hodge_preserves := by
      intro p
      rintro y ⟨x,hx,rfl⟩
      rw [LinearMap.baseChange_smul,LinearMap.smul_apply,← algebraMap_smul ℂ q]
      exact (G.hodge.step p).smul_mem (algebraMap K ℂ q) (f.hodge_preserves p ⟨x,hx,rfl⟩) }

@[simp] theorem linear_field_smul (q : K) (f : FieldMixedHodgeMorphism H G) :
    (q • f).linear=q • f.linear := rfl

def linearAddHom : FieldMixedHodgeMorphism H G →+ (V →ₗ[K] U) where
  toFun := FieldMixedHodgeMorphism.linear
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module K (FieldMixedHodgeMorphism H G) :=
  Function.Injective.module K linearAddHom
    (fun _ _ h => FieldMixedHodgeMorphism.linear_ext h) (fun _ _ => rfl)

def linearHom : FieldMixedHodgeMorphism H G →ₗ[K] (V →ₗ[K] U) where
  toFun := FieldMixedHodgeMorphism.linear
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FieldMixedHodgeMorphism

instance : Linear K (FieldMixedHodgeCat.{u} K) where
  homModule X Y := inferInstanceAs (Module K (FieldMixedHodgeMorphism X.hodge Y.hodge))
  smul_comp X Y Z r f g := by
    apply FieldMixedHodgeMorphism.linear_ext
    exact LinearMap.comp_smul g.linear r f.linear
  comp_smul X Y Z f r g := by
    apply FieldMixedHodgeMorphism.linear_ext
    exact LinearMap.smul_comp r g.linear f.linear

end CodexAIGC.MixedHodge
