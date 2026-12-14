import CodexAIGCCoefficientPolarization
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientBilinearRealification
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V]

/-- The genuine extended original bilinear form agrees with its two-stage
real and complex scalar extension. No nondegeneracy or torsion condition. -/
theorem baseChange_trans (Q : LinearMap.BilinForm R V)
    (x y : ℂ ⊗[ℝ] (ℝ ⊗[R] V)) :
    (Q.baseChange ℝ).baseChange ℂ x y = Q.baseChange ℂ
      (CoefficientRealification.complexEquiv x) (CoefficientRealification.complexEquiv y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b s =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r v =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul r' w =>
          simp only [CoefficientRealification.complexEquiv_tmul,
            LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
            map_mul, IsScalarTower.algebraMap_apply R ℝ ℂ]
          ring
        | add s t hs ht => simp only [TensorProduct.tmul_add,map_add,hs,ht]
      | add t s ht hs => simp only [TensorProduct.tmul_add,map_add,LinearMap.add_apply,ht,hs]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
end CodexAIGC.MixedHodge.CoefficientBilinearRealification