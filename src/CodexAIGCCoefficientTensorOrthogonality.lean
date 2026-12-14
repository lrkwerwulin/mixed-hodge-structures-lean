import CodexAIGCCoefficientTensorFormComparison
import CodexAIGCCoefficientFieldPolarization
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}
  {k l : ℤ} {hk : H.IsWeight k} {hl : G.IsWeight l}

theorem tensor_hodge_orthogonal (P : CoefficientPolarization H k hk)
    (Q : CoefficientPolarization G l hl) (p : ℤ) :
    ((H.tensor G).hodge.step p).orthogonalBilin
      ((CoefficientTensor.form P.form Q.form).baseChange ℂ) =
        (H.tensor G).hodge.step (k+l-p+1) := by
  rw [CoefficientTensor.hodge_step,CoefficientTensor.hodge_step]
  rw [BilinearOrthogonalTransport.orthogonal_comap CoefficientTensor.realTensorComplexEquiv
    ((CoefficientTensor.form P.form Q.form).baseChange ℂ)
    ((CoefficientTensor.form (P.form.baseChange ℝ) (Q.form.baseChange ℝ)).baseChange ℂ)
    (CoefficientTensor.form_realTensorComplex P.form Q.form)]
  congr 1
  have h := (P.realifiedFieldPolarization.tensor Q.realifiedFieldPolarization).hodge_orthogonal p
  change (((H.realHodge.toPure k hk).toFieldPure.tensor
      (G.realHodge.toPure l hl).toFieldPure).hodge.step p).orthogonalBilin
      ((CoefficientTensor.form (P.form.baseChange ℝ) (Q.form.baseChange ℝ)).baseChange ℂ) =
    ((H.realHodge.toPure k hk).toFieldPure.tensor
      (G.realHodge.toPure l hl).toFieldPure).hodge.step (k+l-p+1) at h
  rw [RealHodgeStructure.tensor_toFieldPure_hodge_step,
    RealHodgeStructure.tensor_toFieldPure_hodge_step] at h
  exact h
end CodexAIGC.MixedHodge.CoefficientPolarization