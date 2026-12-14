import CodexAIGCCoefficientTensorOrthogonality
import CodexAIGCCoefficientTensorWeil
import CodexAIGCRealFieldTensorWeil
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}
  {k l : ℤ} {hk : H.IsWeight k} {hl : G.IsWeight l}

theorem tensor_hermitian_comparison (P : CoefficientPolarization H k hk)
    (Q : CoefficientPolarization G l hl) (x y : ℂ ⊗[R] (V ⊗[R] U)) :
    coefficientWeilHermitian (H.tensor G) (CoefficientTensor.form P.form Q.form) x y =
      fieldWeilHermitian
        ((H.realHodge.toPure k hk).toFieldPure.tensor (G.realHodge.toPure l hl).toFieldPure)
        (P.realifiedFieldPolarization.tensor Q.realifiedFieldPolarization).form
        (CoefficientTensor.realTensorComplexEquiv x) (CoefficientTensor.realTensorComplexEquiv y) := by
  unfold coefficientWeilHermitian fieldWeilHermitian
  rw [CoefficientTensor.form_realTensorComplex,
    CoefficientTensor.realTensorComplexEquiv_weil,
    CoefficientTensor.realTensorComplexEquiv_conjugation,
    RealHodgeStructure.tensor_toFieldPure_weil,
    RealFieldPureBridge.conjugation_eq]
  rfl

theorem tensor_positive_hermitian (P : CoefficientPolarization H k hk)
    (Q : CoefficientPolarization G l hl) :
    IsPositiveHermitian (coefficientWeilHermitian (H.tensor G)
      (CoefficientTensor.form P.form Q.form)) := by
  have h := (P.realifiedFieldPolarization.tensor Q.realifiedFieldPolarization).positive_hermitian
  constructor
  · intro x y
    rw [tensor_hermitian_comparison P Q,tensor_hermitian_comparison P Q]
    exact h.1 _ _
  · intro x hx
    rw [tensor_hermitian_comparison P Q]
    apply h.2
    intro hz
    exact hx (CoefficientTensor.realTensorComplexEquiv.injective (by simpa using hz))

/-- Full Definition 2.9 tensor polarization on the genuine original finite
R-module V⊗[R]U. Torsion is retained; no perfect lattice pairing is required. -/
def tensor (P : CoefficientPolarization H k hk) (Q : CoefficientPolarization G l hl) :
    CoefficientPolarization (H.tensor G) (k+l) (H.tensor_isWeight G hk hl) where
  form := CoefficientTensor.form P.form Q.form
  parity_symmetry := CoefficientTensor.form_parity P.form Q.form k l P.parity_symmetry Q.parity_symmetry
  hodge_orthogonal := P.tensor_hodge_orthogonal Q
  positive_hermitian := P.tensor_positive_hermitian Q

@[simp] theorem tensor_form (P : CoefficientPolarization H k hk)
    (Q : CoefficientPolarization G l hl) : (P.tensor Q).form = P.form.tmul Q.form := rfl
end CodexAIGC.MixedHodge.CoefficientPolarization