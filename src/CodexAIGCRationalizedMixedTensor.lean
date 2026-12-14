import CodexAIGCRationalizedMixedSubquotients
import CodexAIGCFieldMixedTensor
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
variable {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

def retainedTensorFieldEquiv :
    K ⊗[R] (V ⊗[R] U) ≃ₗ[K] (K ⊗[R] V) ⊗[K] (K ⊗[R] U) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R K V U

omit [IsNoetherianRing R] [Module.Finite R V] [Module.Finite R U]
  [Algebra K ℝ] [IsScalarTower R K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ] [IsScalarTower R K ℂ] in
@[simp] theorem retainedTensorFieldEquiv_tmul (a : K) (v : V) (u : U) :
    retainedTensorFieldEquiv (a ⊗ₜ[R] (v ⊗ₜ[R] u)) =
      (a ⊗ₜ[R] v) ⊗ₜ[K] (1 ⊗ₜ[R] u) := rfl

/-- Actual R tensor product, retaining the original modules and their torsion. -/
def RationalizedCoefficientMixedHodgeStructure.tensor
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) :
    RationalizedCoefficientMixedHodgeStructure R K e (V ⊗[R] U) where
  fieldHodge := (H.fieldHodge.tensor G.fieldHodge).transport retainedTensorFieldEquiv

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
@[simp] theorem RationalizedCoefficientMixedHodgeStructure.tensor_weight_step
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) (n : ℤ) :
    (H.tensor G).weight.step n =
      (⨆ i : ℤ, tensorSubspace (H.weight.step i) (G.weight.step (n-i))).comap
        retainedTensorFieldEquiv.toLinearMap := rfl

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] in
theorem RationalizedCoefficientMixedHodgeStructure.tensor_hodge_step
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) (p : ℤ) :
    (H.tensor G).hodge.step p =
      (((⨆ i : ℤ, tensorSubspace (H.fieldHodge.hodge.step i)
        (G.fieldHodge.hodge.step (p-i))).map
          FieldTensor.tensorComplexificationEquiv.symm.toLinearMap).comap
            ((retainedTensorFieldEquiv (R := R) (K := K) (V := V) (U := U)).toLinearMap.baseChange ℂ)).comap
              coefficientFieldComplexEquiv.symm.toLinearMap := rfl
end CodexAIGC.MixedHodge