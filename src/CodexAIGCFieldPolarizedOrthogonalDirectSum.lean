import CodexAIGCFieldPureProducts
import Mathlib.LinearAlgebra.Projection

/-! The actual orthogonal direct sum in the field correction of 2.12. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FieldPolarization
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k : ℤ}
  {H : FieldPureHodgeStructure K V k} {J : FieldPureHodgeStructure K U k}

def orthogonalDirectSumEquiv (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) :
    (U × LinearMap.ker (P.orthogonalMorphism f).linear) ≃ₗ[K] V :=
  ((LinearEquiv.ofInjective f.linear hi).prodCongr (LinearEquiv.refl K _)).trans
    (Submodule.prodEquivOfIsCompl _ _ (P.orthogonal_isCompl f hi))

@[simp] theorem orthogonalDirectSumEquiv_apply (P : FieldPolarization H)
    (f : FieldPureHodgeMorphism J H) (hi : Function.Injective f.linear)
    (x : U × LinearMap.ker (P.orthogonalMorphism f).linear) :
    P.orthogonalDirectSumEquiv f hi x = f.linear x.1 + (x.2 : V) := by
  rfl

def orthogonalDirectSumHodgeEquiv (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) :
    FieldPureHodgeEquiv (J.product (P.orthogonalStructure f)) H where
  linearEquiv := P.orthogonalDirectSumEquiv f hi
  preserves := (f.coprod (P.orthogonalMorphism f).kernelInclusion).preserves

theorem orthogonalDirectSum_form (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) (x y : U)
    (a b : LinearMap.ker (P.orthogonalMorphism f).linear) :
    P.form (P.orthogonalDirectSumEquiv f hi (x,a)) (P.orthogonalDirectSumEquiv f hi (y,b)) =
      (P.restrict f hi).form x y + (P.orthogonalPolarization f).form a b := by
  have hb : (b : V) ∈ (LinearMap.range f.linear).orthogonalBilin P.form := by
    rw [← P.orthogonal_kernel_eq f]
    exact b.property
  have ha : (a : V) ∈ (LinearMap.range f.linear).orthogonalBilin P.form := by
    rw [← P.orthogonal_kernel_eq f]
    exact a.property
  have hxb : P.form (f.linear x) b = 0 := hb (f.linear x) ⟨x,rfl⟩
  have hay : P.form a (f.linear y) = 0 := by
    rw [P.parity_symmetry,ha (f.linear y) ⟨y,rfl⟩,mul_zero]
  simp only [orthogonalDirectSumEquiv_apply,map_add,LinearMap.add_apply,hxb,hay,add_zero,zero_add]
  rfl

end CodexAIGC.MixedHodge.FieldPolarization
