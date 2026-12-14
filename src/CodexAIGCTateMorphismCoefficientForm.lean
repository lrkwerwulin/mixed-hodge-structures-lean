import CodexAIGCTatePairingTensorMap

/-! Recovery of a genuine original bilinear form from any actual Tate-valued
Hodge morphism. The morphism condition implies the original orthogonality
inclusion, without adding an orthogonality condition to the input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.TateComplexLattice
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  (hR : Function.Injective (algebraMap R ℂ)) (k : ℤ)
  {H : CoefficientHodgeStructure R V}

def coefficientFormOfMorphism (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k))) :
    LinearMap.BilinForm R V :=
  coefficientPairing hR k (TensorProduct.curry S.linear)

omit [IsScalarTower R ℝ ℂ] in
@[simp] theorem coefficientFormOfMorphism_apply
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k))) (x y : V) :
    coefficientFormOfMorphism hR k S x y =
      (coefficientEquiv R (-k) hR).symm (S.linear (x ⊗ₜ[R] y)) := rfl

omit [IsScalarTower R ℝ ℂ] in
theorem normalizedTensorMap_coefficientForm
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k))) :
    normalizedTensorMap hR k (coefficientFormOfMorphism hR k S) = S.linear := by
  apply TensorProduct.ext'
  intro x y
  have h := congrArg (fun B => B x y)
    (normalizedPairing_coefficient hR k (TensorProduct.curry S.linear))
  simpa only [normalizedTensorMap, TensorProduct.lift.tmul, coefficientFormOfMorphism,
    TensorProduct.curry_apply] using h

theorem coefficientFormOfMorphism_orthogonal_le
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k))) (p : ℤ) :
    H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin
      ((coefficientFormOfMorphism hR k S).baseChange ℂ) := by
  intro y hy x hx
  let z := CoefficientTensor.complexEquiv.symm (x ⊗ₜ[ℂ] y)
  have hxy : x ⊗ₜ[ℂ] y ∈ tensorSubspace (H.hodge.step p) (H.hodge.step (k-p+1)) := by
    refine ⟨(⟨x, hx⟩ : H.hodge.step p) ⊗ₜ[ℂ]
      (⟨y, hy⟩ : H.hodge.step (k-p+1)), ?_⟩
    simp [TensorProduct.mapIncl]
  have hsum : x ⊗ₜ[ℂ] y ∈
      (⨆ a : ℤ, tensorSubspace (H.hodge.step a) (H.hodge.step (k+1-a))) :=
    (le_iSup (fun a : ℤ => tensorSubspace (H.hodge.step a) (H.hodge.step (k+1-a))) p)
      (by simpa only [show k+1-p = k-p+1 by omega] using hxy)
  have hz : z ∈ (H.tensor H).hodge.step (k+1) := by
    rw [CoefficientTensor.native_hodge_step]
    exact ⟨x ⊗ₜ[ℂ] y, hsum, rfl⟩
  have he : S.linear.baseChange ℂ z = 0 := by
    have h := S.preserves_hodge (k+1) ⟨z, hz, rfl⟩
    rw [hodge_step] at h
    simpa only [show ¬ k+1 ≤ -(-k) by omega, if_false, Submodule.mem_bot] using h
  have h := normalizedTensorMap_complex hR k (coefficientFormOfMorphism hR k S) z
  rw [normalizedTensorMap_coefficientForm, he, map_zero] at h
  have hzero : period (-k) * (coefficientFormOfMorphism hR k S).baseChange ℂ x y = 0 := by
    simpa only [z, LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul] using h.symm
  exact (mul_eq_zero.mp hzero).resolve_left (period_ne_zero (-k))

omit [IsScalarTower R ℝ ℂ] in
theorem coefficientFormOfMorphism_parity
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)))
    (hS : ∀ x y : V, S.linear (x ⊗ₜ[R] y) =
      ((-1 : R)^k.natAbs) • S.linear (y ⊗ₜ[R] x)) (x y : V) :
    coefficientFormOfMorphism hR k S x y =
      (-1 : R)^k.natAbs * coefficientFormOfMorphism hR k S y x := by
  have h := congrArg (coefficientEquiv R (-k) hR).symm (hS x y)
  simpa only [map_smul, smul_eq_mul, coefficientFormOfMorphism_apply] using h

@[simp] theorem coefficientFormOfMorphism_pairing {hk : H.IsWeight k}
    (P : CoefficientPolarization H k hk) :
    coefficientFormOfMorphism hR k (pairingHodgeMorphism hR k P) = P.form := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (coefficientEquiv R (-k) hR).symm (normalizedPairing hR k P.form x y) = P.form x y
  simp only [normalizedPairing_apply, LinearEquiv.symm_apply_apply]

end CodexAIGC.MixedHodge.TateComplexLattice
