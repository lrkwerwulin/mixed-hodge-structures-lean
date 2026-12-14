import CodexAIGCRationalizedMixedTensorFiltrationHelpers
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
variable {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

def retainedTensorComplexEquiv :
    ℂ ⊗[R] (V ⊗[R] U) ≃ₗ[ℂ] (ℂ ⊗[R] V) ⊗[ℂ] (ℂ ⊗[R] U) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R ℂ V U

omit [IsNoetherianRing R] [Algebra K ℝ] [IsScalarTower R K ℝ]
  [IsScalarTower K ℝ ℂ] [Module.Finite R V] [Module.Finite R U] in
theorem retainedTensorComplexEquiv_scalar_square :
    (((retainedTensorFieldEquiv (R := R) (K := K) (V := V) (U := U)).baseChange K ℂ _ _).trans
      FieldTensor.tensorComplexificationEquiv).trans
        (TensorProduct.congr (coefficientFieldComplexEquiv (R := R) (K := K) (V := V))
          (coefficientFieldComplexEquiv (R := R) (K := K) (V := U))) =
      (coefficientFieldComplexEquiv (R := R) (K := K) (V := V ⊗[R] U)).trans
        retainedTensorComplexEquiv := by
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul v u =>
        simp [retainedTensorFieldEquiv, FieldTensor.tensorComplexificationEquiv,
          coefficientFieldComplexEquiv, retainedTensorComplexEquiv]

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] in
theorem RationalizedCoefficientMixedHodgeStructure.tensor_hodge_step_native
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) (p : ℤ) :
    (H.tensor G).hodge.step p =
      (⨆ i : ℤ, tensorSubspace (H.hodge.step i) (G.hodge.step (p-i))).map
        retainedTensorComplexEquiv.symm.toLinearMap := by
  let eV := coefficientFieldComplexEquiv (R := R) (K := K) (V := V)
  let eU := coefficientFieldComplexEquiv (R := R) (K := K) (V := U)
  let eT := coefficientFieldComplexEquiv (R := R) (K := K) (V := V ⊗[R] U)
  let eK := (retainedTensorFieldEquiv (R := R) (K := K) (V := V) (U := U)).baseChange K ℂ _ _
  let eC := FieldTensor.tensorComplexificationEquiv (K := K) (V := K ⊗[R] V) (U := K ⊗[R] U)
  let eB := TensorProduct.congr eV eU
  let eN := retainedTensorComplexEquiv (R := R) (V := V) (U := U)
  let S := ⨆ i : ℤ, tensorSubspace (H.fieldHodge.hodge.step i) (G.fieldHodge.hodge.step (p-i))
  have hV (i : ℤ) : H.hodge.step i = (H.fieldHodge.hodge.step i).map eV.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have hU (i : ℤ) : G.hodge.step i = (G.fieldHodge.hodge.step i).map eU.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have hs : S.map eB.toLinearMap =
      ⨆ i : ℤ, tensorSubspace (H.hodge.step i) (G.hodge.step (p-i)) := by
    change (⨆ i : ℤ, tensorSubspace (H.fieldHodge.hodge.step i)
      (G.fieldHodge.hodge.step (p-i))).map (TensorProduct.map eV.toLinearMap eU.toLinearMap) = _
    rw [Submodule.map_iSup]
    apply iSup_congr
    intro i
    rw [TensorSubspaceMaps.map_eq, ← hV i, ← hU (p-i)]
  rw [RationalizedCoefficientMixedHodgeStructure.tensor_hodge_step, ← hs]
  change ((S.map eC.symm.toLinearMap).comap eK.toLinearMap).comap eT.symm.toLinearMap =
    (S.map eB.toLinearMap).map eN.symm.toLinearMap
  simp only [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
  ext x
  change (eC (eK (eT.symm x)) ∈ S) ↔ (eB.symm (eN x) ∈ S)
  have he : eC (eK (eT.symm x)) = eB.symm (eN x) := by
    apply eB.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := congrArg (fun q => q (eT.symm x))
      (retainedTensorComplexEquiv_scalar_square (R := R) (K := K) (V := V) (U := U))
    change eB (eC (eK (eT.symm x))) = eN (eT (eT.symm x)) at h
    simpa only [LinearEquiv.apply_symm_apply] using h
  rw [he]
end CodexAIGC.MixedHodge