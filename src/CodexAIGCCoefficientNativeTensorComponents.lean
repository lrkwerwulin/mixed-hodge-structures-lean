import CodexAIGCCoefficientNativeTensorHodge

/-! Genuine native complex tensor components for arbitrary coefficient
Hodge structures, without descent of individual weights to the coefficient ring. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

theorem component (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U)
    (d : ℤ × ℤ) :
    (H.tensor G).component d = ((H.realHodge.tensor G.realHodge).component d).comap
      realTensorComplexEquiv.toLinearMap := by
  change (((H.realHodge.tensor G.realHodge).component d).map
    (realEquiv.symm.toLinearMap.baseChange ℂ)).comap
      CoefficientRealification.complexEquiv.symm.toLinearMap = _
  rw [show realEquiv.symm.toLinearMap.baseChange ℂ =
    (realEquiv.baseChange ℝ ℂ).symm.toLinearMap from rfl]
  rw [Submodule.map_equiv_eq_comap_symm]
  rfl

/-- The native tensor decomposition is the sum of genuine tensor images of the original components. -/
theorem native_component (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U)
    (d : ℤ × ℤ) :
    (H.tensor G).component d =
      (⨆ i : RealHodgeStructure.TensorIndex, ⨆ (_ : RealHodgeStructure.tensorDegree i = d),
        tensorSubspace (H.component i.1) (G.component i.2)).map complexEquiv.symm.toLinearMap := by
  let eV := CoefficientRealification.complexEquiv (R := R) (V := V)
  let eU := CoefficientRealification.complexEquiv (R := R) (V := U)
  let eT := CoefficientRealification.complexEquiv (R := R) (V := V ⊗[R] U)
  let eR := (realEquiv (R := R) (V := V) (U := U)).baseChange ℝ ℂ
  let eC := RealComplexification.tensorComplexificationEquiv
    (V := ℝ ⊗[R] V) (U := ℝ ⊗[R] U)
  let eB := TensorProduct.congr eV eU
  let eN := complexEquiv (R := R) (V := V) (U := U)
  let S := ⨆ i : RealHodgeStructure.TensorIndex, ⨆ (_ : RealHodgeStructure.tensorDegree i = d),
    tensorSubspace (H.realHodge.component i.1) (G.realHodge.component i.2)
  have hV (a : ℤ × ℤ) : H.component a = (H.realHodge.component a).map eV.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have hU (a : ℤ × ℤ) : G.component a = (G.realHodge.component a).map eU.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have hs : S.map eB.toLinearMap =
      ⨆ i : RealHodgeStructure.TensorIndex, ⨆ (_ : RealHodgeStructure.tensorDegree i = d),
        tensorSubspace (H.component i.1) (G.component i.2) := by
    change (⨆ i : RealHodgeStructure.TensorIndex, ⨆ (_ : RealHodgeStructure.tensorDegree i = d),
        tensorSubspace (H.realHodge.component i.1) (G.realHodge.component i.2)).map
          (TensorProduct.map eV.toLinearMap eU.toLinearMap) = _
    simp only [Submodule.map_iSup, tensorSubspace_map_eq, ← hV, ← hU]
  rw [component, RealHodgeStructure.tensor_component, ← hs]
  change (⨆ i : RealHodgeStructure.TensorIndex, ⨆ (_ : RealHodgeStructure.tensorDegree i = d),
      (tensorSubspace (H.realHodge.component i.1) (G.realHodge.component i.2)).map
        eC.symm.toLinearMap).comap (eT.symm.trans eR).toLinearMap =
      (S.map eB.toLinearMap).map eN.symm.toLinearMap
  simp only [← Submodule.map_iSup]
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
