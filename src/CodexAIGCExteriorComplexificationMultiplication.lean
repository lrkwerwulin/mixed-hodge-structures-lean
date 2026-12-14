import CodexAIGCExteriorComplexificationBasis
import CodexAIGCFieldQuotientHodgeProducts

/-! The actual scalar-extension comparison commutes with actual exterior
multiplication. Prepared source awaiting compilation. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {M I : Type*} [AddCommGroup M] [Module ℝ M] [LinearOrder I]

/-- The genuine multiplication square, using the actual tensor scalar-extension
comparison and the universal alternating-quotient multiplication on both sides. -/
theorem exteriorComplexification_multiplication_square (b : Module.Basis I ℝ M) (n m : ℕ) :
    (exteriorComplexificationBasisEquiv b (n+m)).toLinearMap.comp
      (((FieldExteriorPower.multiplication (K := ℝ) (V := M) n m).baseChange ℂ).comp
        (FieldTensor.tensorComplexificationEquiv (K := ℝ)
          (V := ⋀[ℝ]^n M) (U := ⋀[ℝ]^m M)).symm.toLinearMap) =
    (FieldExteriorPower.multiplication (K := ℂ) (V := Carrier M) n m).comp
      (TensorProduct.map (exteriorComplexificationBasisEquiv b n).toLinearMap
        (exteriorComplexificationBasisEquiv b m).toLinearMap) := by
  apply TensorProduct.ext
  apply ((b.exteriorPower n).baseChange ℂ).ext
  intro s
  apply ((b.exteriorPower m).baseChange ℂ).ext
  intro t
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.compr₂ₛₗ_apply,
    Module.Basis.baseChange_apply, FieldTensor.tensorComplexificationEquiv_symm_tmul,
    one_mul, LinearMap.baseChange_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe]
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    FieldExteriorPower.multiplication_ιMulti, exteriorComplexificationBasisEquiv_ιMulti,
    one_smul]
  congr 1
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

end CodexAIGC.MixedHodge