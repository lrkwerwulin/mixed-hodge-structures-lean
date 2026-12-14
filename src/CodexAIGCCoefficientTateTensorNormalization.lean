import CodexAIGCTateLatticeComplexification
import CodexAIGCCoefficientNativeTensorHodge

/-! Actual Tate tensor modules and their coefficient-basis normalization.
The original coefficient module, including its torsion, is retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTate
variable {R V : Type*} [CommRing R] [Algebra R ℂ]
  [AddCommGroup V] [Module R V]

/-- The basis-normalized native complex Tate line. -/
def coefficientComplexEquiv (r : ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    (ℂ ⊗[R] TateComplexLattice.Carrier R r) ≃ₗ[ℂ] ℂ :=
  ((TateComplexLattice.coefficientEquiv R r hR).symm.baseChange R ℂ).trans
    (TensorProduct.AlgebraTensorModule.rid R ℂ ℂ)

@[simp] theorem coefficientComplexEquiv_tmul (r : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) (z : ℂ)
    (x : TateComplexLattice.Carrier R r) :
    coefficientComplexEquiv r hR (z ⊗ₜ[R] x) =
      (algebraMap R ℂ ((TateComplexLattice.coefficientEquiv R r hR).symm x)) * z := by
  change (TateComplexLattice.coefficientEquiv R r hR).symm x • z = _
  exact Algebra.smul_def _ _

/-- Choosing the actual Tate generator identifies the original tensor module with V. -/
def basisEquiv (r : ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    (V ⊗[R] TateComplexLattice.Carrier R r) ≃ₗ[R] V :=
  (TensorProduct.congr (LinearEquiv.refl R V)
    (TateComplexLattice.coefficientEquiv R r hR).symm).trans (TensorProduct.rid R V)

@[simp] theorem basisEquiv_tmul (r : ℤ) (hR : Function.Injective (algebraMap R ℂ))
    (v : V) (x : TateComplexLattice.Carrier R r) :
    basisEquiv r hR (v ⊗ₜ[R] x) =
      (TateComplexLattice.coefficientEquiv R r hR).symm x • v := rfl

/-- Native scalar extension followed by the normalized Tate coefficient. -/
def complexEquiv (r : ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    (ℂ ⊗[R] (V ⊗[R] TateComplexLattice.Carrier R r)) ≃ₗ[ℂ] (ℂ ⊗[R] V) :=
  (CoefficientTensor.complexEquiv.trans
    (TensorProduct.congr (LinearEquiv.refl ℂ (ℂ ⊗[R] V))
      (coefficientComplexEquiv r hR))).trans (TensorProduct.rid ℂ (ℂ ⊗[R] V))

@[simp] theorem complexEquiv_tmul (r : ℤ) (hR : Function.Injective (algebraMap R ℂ))
    (z : ℂ) (v : V) (x : TateComplexLattice.Carrier R r) :
    complexEquiv r hR (z ⊗ₜ[R] (v ⊗ₜ[R] x)) =
      (algebraMap R ℂ ((TateComplexLattice.coefficientEquiv R r hR).symm x)) •
        (z ⊗ₜ[R] v) := by
  simp only [complexEquiv, LinearEquiv.trans_apply, CoefficientTensor.complexEquiv_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, coefficientComplexEquiv_tmul,
    mul_one, TensorProduct.rid_tmul]

theorem complexEquiv_comp_tensorSymm (r : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) :
    (complexEquiv (V := V) r hR).toLinearMap.comp
      (CoefficientTensor.complexEquiv (R := R) (V := V)
        (U := TateComplexLattice.Carrier R r)).symm.toLinearMap =
      (TensorProduct.rid ℂ (ℂ ⊗[R] V)).toLinearMap.comp
        (TensorProduct.map (LinearMap.id : (ℂ ⊗[R] V) →ₗ[ℂ] (ℂ ⊗[R] V))
          (coefficientComplexEquiv r hR).toLinearMap) := by
  apply LinearMap.ext
  intro x
  change (TensorProduct.rid ℂ (ℂ ⊗[R] V))
      ((TensorProduct.congr (LinearEquiv.refl ℂ (ℂ ⊗[R] V))
        (coefficientComplexEquiv r hR))
          (CoefficientTensor.complexEquiv (CoefficientTensor.complexEquiv.symm x))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The normalization is the actual scalar extension of the coefficient-basis equivalence. -/
theorem basisEquiv_baseChange (r : ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    (basisEquiv (V := V) r hR).baseChange R ℂ = complexEquiv r hR := by
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul v x =>
      simp only [LinearEquiv.baseChange_tmul, basisEquiv_tmul, complexEquiv_tmul]
      simp [TensorProduct.smul_tmul', Algebra.smul_def]

variable [Algebra R ℝ] [IsScalarTower R ℝ ℂ] [Module.Finite R V]

/-- Definition 2.3 uses the genuine coefficient tensor product with the actual Tate lattice. -/
def twist (H : CoefficientHodgeStructure R V) (r : ℤ) :
    CoefficientHodgeStructure R (V ⊗[R] TateComplexLattice.Carrier R r) :=
  H.tensor (TateComplexLattice.hodge R r)

omit [IsScalarTower R ℝ ℂ] in
theorem twist_isWeight (H : CoefficientHodgeStructure R V) (r k : ℤ)
    (hk : H.IsWeight k) : (twist H r).IsWeight (k - 2*r) := by
  simpa only [twist, sub_eq_add_neg, neg_mul] using
    H.tensor_isWeight (TateComplexLattice.hodge R r) hk
      (TateComplexLattice.hodge_isWeight R r)

end CodexAIGC.MixedHodge.CoefficientTate
