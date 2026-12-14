import CodexAIGCRationalizedMixedTensor
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
variable {V U V' U' : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup V'] [Module R V'] [Module.Finite R V']
  [AddCommGroup U'] [Module R U'] [Module.Finite R U']

omit [IsNoetherianRing R] [Module.Finite R V] [Module.Finite R U]
  [Module.Finite R V'] [Module.Finite R U'] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] in
theorem retainedTensorFieldEquiv_map (f : V →ₗ[R] V') (g : U →ₗ[R] U') :
    (retainedTensorFieldEquiv (K := K)).toLinearMap.comp
      ((TensorProduct.map f g).baseChange K) =
    (TensorProduct.map (f.baseChange K) (g.baseChange K)).comp
      retainedTensorFieldEquiv.toLinearMap := by
  ext a v
  rfl

namespace RationalizedCoefficientMixedHodgeMorphism
variable {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
  {H' : RationalizedCoefficientMixedHodgeStructure R K e V'}
  {G' : RationalizedCoefficientMixedHodgeStructure R K e U'}

def tensor (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism G G') :
    RationalizedCoefficientMixedHodgeMorphism (H.tensor G) (H'.tensor G') := by
  let ef := retainedTensorFieldEquiv (R := R) (K := K) (V := V) (U := U)
  let et := retainedTensorFieldEquiv (R := R) (K := K) (V := V') (U := U')
  let t := ((H'.fieldHodge.tensor G'.fieldHodge).transportInv et).comp
    ((f.fieldMorphism.tensor g.fieldMorphism).comp
      ((H.fieldHodge.tensor G.fieldHodge).transportMap ef))
  apply ofFieldMap (TensorProduct.map f.linear g.linear) t
  apply LinearMap.ext
  intro x
  apply et.injective
  change et (et.symm ((TensorProduct.map (f.linear.baseChange K) (g.linear.baseChange K)) (ef x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun (retainedTensorFieldEquiv_map f.linear g.linear) x).symm

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
@[simp] theorem tensor_linear (f : RationalizedCoefficientMixedHodgeMorphism H H')
    (g : RationalizedCoefficientMixedHodgeMorphism G G') :
    (f.tensor g).linear = TensorProduct.map f.linear g.linear := rfl

end RationalizedCoefficientMixedHodgeMorphism
end CodexAIGC.MixedHodge