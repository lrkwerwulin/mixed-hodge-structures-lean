import CodexAIGCCoefficientTensorHodgeComparison
import CodexAIGCTensorSubspaceImages

/-! The Hodge filtration on the genuine original coefficient tensor module
is the convolution on its native complexification. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

theorem native_hodge_step (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) (p : ℤ) :
    (H.tensor G).hodge.step p =
      (⨆ a : ℤ, tensorSubspace (H.hodge.step a) (G.hodge.step (p-a))).map
        complexEquiv.symm.toLinearMap := by
  let eV := CoefficientRealification.complexEquiv (R := R) (V := V)
  let eU := CoefficientRealification.complexEquiv (R := R) (V := U)
  let eT := CoefficientRealification.complexEquiv (R := R) (V := V ⊗[R] U)
  let eR := (realEquiv (R := R) (V := V) (U := U)).baseChange ℝ ℂ _ _
  let eC := RealComplexification.tensorComplexificationEquiv
    (V := ℝ ⊗[R] V) (U := ℝ ⊗[R] U)
  let eB := TensorProduct.congr eV eU
  let eN := complexEquiv (R := R) (V := V) (U := U)
  let S := ⨆ a : ℤ, tensorSubspace (H.realHodge.hodge.step a)
    (G.realHodge.hodge.step (p-a))
  have hV (a : ℤ) : H.hodge.step a = (H.realHodge.hodge.step a).map eV.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have hU (a : ℤ) : G.hodge.step a = (G.realHodge.hodge.step a).map eU.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have hs : S.map eB.toLinearMap =
      ⨆ a : ℤ, tensorSubspace (H.hodge.step a) (G.hodge.step (p-a)) := by
    change (⨆ a : ℤ, tensorSubspace (H.realHodge.hodge.step a)
      (G.realHodge.hodge.step (p-a))).map
        (TensorProduct.map eV.toLinearMap eU.toLinearMap) = _
    rw [Submodule.map_iSup]
    apply iSup_congr
    intro a
    rw [tensorSubspace_map_eq, ← hV a, ← hU (p-a)]
  rw [hodge_step, RealHodgeStructure.tensor_hodge_step, ← hs, ← Submodule.map_iSup]
  change (S.map eC.symm.toLinearMap).comap (eT.symm.trans eR).toLinearMap =
    (S.map eB.toLinearMap).map eN.symm.toLinearMap
  simp only [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
  ext x
  change (eC (eR (eT.symm x)) ∈ S) ↔ (eB.symm (eN x) ∈ S)
  have he : eC (eR (eT.symm x)) = eB.symm (eN x) := by
    apply eB.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := congrArg (fun q => q (eT.symm x))
      (scalar_square (R := R) (V := V) (U := U))
    change eB (eC (eR (eT.symm x))) = eN (eT (eT.symm x)) at h
    simpa only [LinearEquiv.apply_symm_apply] using h
  rw [he]

end CodexAIGC.MixedHodge.CoefficientTensor
