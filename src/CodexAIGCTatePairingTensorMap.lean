import CodexAIGCTatePairingComplexification
import CodexAIGCCoefficientNativeTensorHodge
import CodexAIGCBilinearFilteredTensor
import CodexAIGCCoefficientPolarization

/-! The period-normalized actual coefficient pairing is an actual Hodge
morphism to the literal Tate lattice. Its filtration preservation is
derived from the original polarization orthogonality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.TateComplexLattice
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  (hR : Function.Injective (algebraMap R ℂ)) (k : ℤ)

def normalizedTensorMap (Q : LinearMap.BilinForm R V) :
    (V ⊗[R] V) →ₗ[R] Carrier R (-k) :=
  TensorProduct.lift (normalizedPairing hR k Q)

omit [Algebra R ℝ] [IsScalarTower R ℝ ℂ] [Module.Finite R V] in
theorem normalizedTensorMap_complex (Q : LinearMap.BilinForm R V)
    (x : ℂ ⊗[R] (V ⊗[R] V)) :
    complexEvaluationEquiv R (-k) hR ((normalizedTensorMap hR k Q).baseChange ℂ x) =
      period (-k) * TensorProduct.lift (Q.baseChange ℂ) (CoefficientTensor.complexEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t s ht hs => simp only [TensorProduct.tmul_add, map_add, ht, hs, mul_add]
      | tmul v w =>
          simp only [LinearMap.baseChange_tmul, normalizedTensorMap, TensorProduct.lift.tmul,
            complexEvaluationEquiv_tmul, normalizedPairing_period,
            CoefficientTensor.complexEquiv_tmul, LinearMap.BilinForm.baseChange_tmul,
            Algebra.smul_def, mul_one]
          ring

def pairingHodgeMorphism {H : CoefficientHodgeStructure R V} {hk : H.IsWeight k}
    (P : CoefficientPolarization H k hk) :
    CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)) :=
  CoefficientHodgeMorphism.ofFiltered (k+k)
    (H.tensor_isWeight H hk hk)
    (by convert hodge_isWeight R (-k) using 1; omega)
    (normalizedTensorMap hR k P.form) (by
      intro p
      rw [hodge_step]
      by_cases hp : p ≤ k
      · simp only [neg_neg, hp, if_true]
        exact le_top
      · simp only [neg_neg, hp, if_false]
        rintro y ⟨x, hx, rfl⟩
        apply (complexEvaluationEquiv R (-k) hR).injective
        rw [map_zero, normalizedTensorMap_complex]
        have hc : CoefficientTensor.complexEquiv x ∈
            (H.hodge.tensorConvolution H.hodge).step p := by
          rw [CoefficientTensor.native_hodge_step] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
            DecreasingFiltration.tensorConvolution] using! hz
        have hz : TensorProduct.lift (P.form.baseChange ℂ)
            (CoefficientTensor.complexEquiv x) = 0 :=
          bilinear_convolution_le_ker (P.form.baseChange ℂ) H.hodge k p (by omega)
            (fun a => (P.hodge_orthogonal a).ge) hc
        rw [hz, mul_zero])

@[simp] theorem pairingHodgeMorphism_linear {H : CoefficientHodgeStructure R V}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk) :
    (pairingHodgeMorphism hR k P).linear = normalizedTensorMap hR k P.form := rfl

end CodexAIGC.MixedHodge.TateComplexLattice
