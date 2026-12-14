import CodexAIGCSl2PolynomialStringBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.DirectSum.Module

/-! Tensor multiplicity coordinates use the genuine polynomial representation
basis L^j(x^m), so a basis tensor corresponds to the actual j-th primitive copy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open scoped TensorProduct DirectSum
variable (P : Type*) [AddCommGroup P] [Module ℝ P]

def tensorCoordinates (m : ℕ) :
    Homogeneous m ⊗[ℝ] P ≃ₗ[ℝ] ⨁ (_j : Fin (m+1)), P :=
  (TensorProduct.equivFinsuppOfBasisLeft (N := P) (primitiveBasis m)).trans
    ((Finsupp.linearEquivFunOnFinite (R := ℝ) (M := P) (α := Fin (m+1))).trans
      (DirectSum.linearEquivFunOnFintype ℝ (Fin (m+1)) (fun _ => P)).symm)

@[simp] theorem tensorCoordinates_basis_tmul (m : ℕ) (j : Fin (m+1)) (v : P) :
    tensorCoordinates P m (primitiveBasis m j ⊗ₜ[ℝ] v) =
      DirectSum.lof ℝ (Fin (m+1)) (fun _ => P) j v := by
  apply (DirectSum.linearEquivFunOnFintype ℝ (Fin (m+1)) (fun _ => P)).injective
  ext i
  simp only [tensorCoordinates, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Finsupp.linearEquivFunOnFinite_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, DirectSum.linearEquivFunOnFintype_lof]
  by_cases h : j=i <;> simp [h]

@[simp] theorem tensorCoordinates_symm_lof (m : ℕ) (j : Fin (m+1)) (v : P) :
    (tensorCoordinates P m).symm (DirectSum.lof ℝ (Fin (m+1)) (fun _ => P) j v) =
      primitiveBasis m j ⊗ₜ[ℝ] v := by
  rw [← tensorCoordinates_basis_tmul P m j v, LinearEquiv.symm_apply_apply]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
