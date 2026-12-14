import CodexAIGCCoefficientHodgeTensor
import CodexAIGCCoefficientHodgeCategories
import CodexAIGCRealHodgeEvaluationCoevaluation

/-! Tensor maps on the actual original coefficient modules. The canonical
real scalar-extension square derives Hodge preservation on the transported
real decompositions, without an extra compatibility assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R V U V' U' : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]
  [AddCommGroup V'] [Module R V'] [AddCommGroup U'] [Module R U']

namespace CoefficientTensor

theorem realEquiv_naturality (f : V →ₗ[R] V') (g : U →ₗ[R] U') :
    (TensorProduct.map (f.baseChange ℝ) (g.baseChange ℝ)).comp
      (realEquiv (R := R) (V := V) (U := U)).toLinearMap =
    (realEquiv (R := R) (V := V') (U := U')).toLinearMap.comp
      ((TensorProduct.map f g).baseChange ℝ) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul v u => simp [realEquiv]

end CoefficientTensor

namespace CoefficientHodgeMorphism
variable [Module.Finite R V] [Module.Finite R U]
  [Module.Finite R V'] [Module.Finite R U']
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}
  {H' : CoefficientHodgeStructure R V'} {G' : CoefficientHodgeStructure R U'}

def tensor (f : CoefficientHodgeMorphism H H') (g : CoefficientHodgeMorphism G G') :
    CoefficientHodgeMorphism (H.tensor G) (H'.tensor G') := by
  let e := CoefficientTensor.realEquiv (R := R) (V := V) (U := U)
  let e' := CoefficientTensor.realEquiv (R := R) (V := V') (U := U')
  let t := (RealHodgeMorphism.transportMap (H'.realHodge.tensor G'.realHodge) e'.symm).comp
    ((f.realify.tensor g.realify).comp
      (RealHodgeMorphism.transportInv (H.realHodge.tensor G.realHodge) e.symm))
  have he : t.linear = (TensorProduct.map f.linear g.linear).baseChange ℝ := by
    apply LinearMap.ext
    intro x
    apply e'.injective
    dsimp [t, RealHodgeMorphism.comp, RealHodgeMorphism.transportMap,
      RealHodgeMorphism.transportInv, RealHodgeMorphism.equivInverse,
      RealHodgeMorphism.tensor, CoefficientHodgeMorphism.realify]
    rw [LinearEquiv.apply_symm_apply]
    change TensorProduct.map (f.linear.baseChange ℝ) (g.linear.baseChange ℝ) (e x) =
      e' ((TensorProduct.map f.linear g.linear).baseChange ℝ x)
    exact LinearMap.congr_fun (CoefficientTensor.realEquiv_naturality f.linear g.linear) x
  refine ⟨TensorProduct.map f.linear g.linear, ?_⟩
  intro i
  have ht := t.preserves i
  rw [he] at ht
  exact ht

@[simp] theorem tensor_linear (f : CoefficientHodgeMorphism H H')
    (g : CoefficientHodgeMorphism G G') :
    (f.tensor g).linear = TensorProduct.map f.linear g.linear := rfl

end CoefficientHodgeMorphism
end CodexAIGC.MixedHodge
