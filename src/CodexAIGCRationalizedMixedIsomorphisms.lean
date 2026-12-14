import CodexAIGCRationalizedMixedStrictness
import CodexAIGCRationalizedMixedCategories
import CodexAIGCIsomorphisms

/-! Corollary 3.7 on the original coefficient modules: an actual R-linear
isomorphism has a filtration-preserving actual R-linear inverse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K]
  [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower R K ℂ]
  {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
namespace RationalizedCoefficientMixedHodgeMorphism
variable {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}

def inverse (f : RationalizedCoefficientMixedHodgeMorphism H G) (hf : Function.Bijective f.linear) :
    RationalizedCoefficientMixedHodgeMorphism G H where
  linear := (LinearEquiv.ofBijective f.linear hf).symm.toLinearMap
  weight_preserves := by
    intro n
    let a := (LinearEquiv.ofBijective f.linear hf).baseChange R K V U
    exact strict_inverse_preserves a (H.weight.step n) (G.weight.step n) (f.strict_weight_step n)
  hodge_preserves := by
    apply (hodge_preserves_iff_direct _).mpr
    intro p
    let a := (LinearEquiv.ofBijective f.linear hf).baseChange R ℂ V U
    exact strict_inverse_preserves a (H.hodge.step p) (G.hodge.step p) (f.strict_hodge_step p)

@[simp] theorem inverse_comp (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (hf : Function.Bijective f.linear) : comp (f.inverse hf) f=id H := by
  apply linear_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).symm_apply_apply x

@[simp] theorem comp_inverse (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (hf : Function.Bijective f.linear) : comp f (f.inverse hf)=id G := by
  apply linear_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).apply_symm_apply x

end RationalizedCoefficientMixedHodgeMorphism
end CodexAIGC.MixedHodge
