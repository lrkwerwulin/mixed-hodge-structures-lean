import CodexAIGCFieldTensorPowerFiltration
import CodexAIGCPureHodgeAlgebra

/-! Actual field tensor-algebra concatenation preserves the intrinsic Hodge
filtration. Prepared source; real compilation is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open FieldComplexification FieldTensor
variable {K : Type} [Field K] [Algebra K ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Scalar extension of concatenation is concatenation of the actual complex factors. -/
theorem fieldTensorPowerComplexificationEquiv_mul (n m : ℕ) :
    (FieldTensorPowers.complexEquiv (V := V) (n+m)).toLinearMap.comp
      ((TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ) =
    (TensorPower.mulEquiv (R := ℂ) (M := FieldComplexification.Carrier (K := K) V) (n := n) (m := m)).toLinearMap.comp
      ((TensorProduct.map (FieldTensorPowers.complexEquiv n).toLinearMap
        (FieldTensorPowers.complexEquiv m).toLinearMap).comp
          FieldTensor.tensorComplexificationEquiv.toLinearMap) := by
  let L := (FieldTensorPowers.complexEquiv (V := V) (n+m)).toLinearMap.comp
      ((TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ)
  let R := (TensorPower.mulEquiv (R := ℂ) (M := FieldComplexification.Carrier (K := K) V) (n := n) (m := m)).toLinearMap.comp
      ((TensorProduct.map (FieldTensorPowers.complexEquiv n).toLinearMap
        (FieldTensorPowers.complexEquiv m).toLinearMap).comp
          FieldTensor.tensorComplexificationEquiv.toLinearMap)
  apply TensorProduct.AlgebraTensorModule.ext
  intro z t
  let l := (L.restrictScalars K).comp (TensorProduct.mk K ℂ _ z)
  let r := (R.restrictScalars K).comp (TensorProduct.mk K ℂ _ z)
  have hh : l=r := by
    apply TensorProduct.ext
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro g
    change FieldTensorPowers.complexEquiv (n+m)
      (z ⊗ₜ[K] TensorPower.mulEquiv ((PiTensorProduct.tprod K f) ⊗ₜ[K] PiTensorProduct.tprod K g)) =
      TensorPower.mulEquiv ((FieldTensorPowers.complexEquiv n (z ⊗ₜ[K] PiTensorProduct.tprod K f)) ⊗ₜ[ℂ]
        (FieldTensorPowers.complexEquiv m ((1:ℂ) ⊗ₜ[K] PiTensorProduct.tprod K g)))
    rw [← TensorPower.gMul_def,TensorPower.tprod_mul_tprod,
      FieldTensorPowers.complexEquiv_tprod,FieldTensorPowers.complexEquiv_tprod,
      FieldTensorPowers.complexEquiv_tprod,one_smul,← TensorProduct.smul_tmul',map_smul,
      ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
    congr 2
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  exact LinearMap.congr_fun hh t

/-- Actual complexified homogeneous multiplication, after the canonical tensor base change. -/
def fieldTensorPowerMulComplex (n m : ℕ) : FieldComplexification.Carrier (K := K) (TensorPower K n V) ⊗[ℂ]
    FieldComplexification.Carrier (K := K) (TensorPower K m V) →ₗ[ℂ] FieldComplexification.Carrier (K := K) (TensorPower K (n+m) V) :=
  ((TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ).comp
    FieldTensor.tensorComplexificationEquiv.symm.toLinearMap

omit [FiniteDimensional K V] in
theorem fieldTensorPowerMulComplex_tprod (n m : ℕ) (x : Fin n → FieldComplexification.Carrier (K := K) V)
    (y : Fin m → FieldComplexification.Carrier (K := K) V) :
    fieldTensorPowerMulComplex n m
      (((FieldTensorPowers.complexEquiv n).symm (PiTensorProduct.tprod ℂ x)) ⊗ₜ[ℂ]
        ((FieldTensorPowers.complexEquiv m).symm (PiTensorProduct.tprod ℂ y))) =
      (FieldTensorPowers.complexEquiv (n+m)).symm
        (PiTensorProduct.tprod ℂ (Fin.append x y)) := by
  unfold fieldTensorPowerMulComplex
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply (FieldTensorPowers.complexEquiv (V := V) (n+m)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hh := LinearMap.congr_fun (fieldTensorPowerComplexificationEquiv_mul (V := V) n m)
    (FieldTensor.tensorComplexificationEquiv.symm
      (((FieldTensorPowers.complexEquiv n).symm (PiTensorProduct.tprod ℂ x)) ⊗ₜ[ℂ]
        ((FieldTensorPowers.complexEquiv m).symm (PiTensorProduct.tprod ℂ y))))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul] at hh
  simpa only [LinearMap.comp_apply,LinearEquiv.apply_symm_apply,TensorProduct.map_tmul,
    ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod] using hh

variable [Algebra K ℝ] [IsScalarTower K ℝ ℂ]

namespace FieldPureHodgeStructure
variable {k : ℤ}

theorem tensorPowerMul_multi_mem (H : FieldPureHodgeStructure K V k) (n m : ℕ)
    (r : Fin n → ℤ) (s : Fin m → ℤ)
    (x : FieldComplexification.Carrier (K := K) (TensorPower K n V)) (hx : x∈H.tensorPowerMultiComponent n r)
    (y : FieldComplexification.Carrier (K := K) (TensorPower K m V)) (hy : y∈H.tensorPowerMultiComponent m s) :
    fieldTensorPowerMulComplex n m (x ⊗ₜ[ℂ] y) ∈
      (H.tensorPower (n+m)).hodge.step ((∑ i,r i)+(∑ j,s j)) := by
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hy
  induction u using PiTensorProduct.induction_on with
  | add u w hu hw =>
    simpa only [map_add,TensorProduct.add_tmul] using Submodule.add_mem _ hu hw
  | smul_tprod a f =>
    induction v using PiTensorProduct.induction_on with
    | add v w hv hw =>
      simpa only [map_add,TensorProduct.tmul_add] using Submodule.add_mem _ hv hw
    | smul_tprod b g =>
      simp only [map_smul,PiTensorProduct.mapIncl,PiTensorProduct.map_tprod,
        ← TensorProduct.smul_tmul',TensorProduct.tmul_smul]
      apply Submodule.smul_mem
      apply Submodule.smul_mem
      change fieldTensorPowerMulComplex n m
        (((FieldTensorPowers.complexEquiv n).symm (PiTensorProduct.tprod ℂ (fun i => (f i : FieldComplexification.Carrier (K := K) V)))) ⊗ₜ[ℂ]
          ((FieldTensorPowers.complexEquiv m).symm (PiTensorProduct.tprod ℂ (fun i => (g i : FieldComplexification.Carrier (K := K) V))))) ∈ _
      rw [fieldTensorPowerMulComplex_tprod]
      have ht := H.tensorPower_tprod_mem_hodge (n+m) (Fin.append r s)
        (Fin.append (fun i => (f i : FieldComplexification.Carrier (K := K) V)) (fun i => (g i : FieldComplexification.Carrier (K := K) V))) (by
          intro i
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simpa using H.component_le_step _ _ (f i).property
          · simpa using H.component_le_step _ _ (g i).property)
      simpa [Fin.sum_univ_add] using ht

/-- The actual tensor-algebra concatenation preserves the actual Hodge filtration. -/
theorem tensorPowerMul_preserves (H : FieldPureHodgeStructure K V k) (n m : ℕ) (p : ℤ) :
    (((H.tensorPower n).tensor (H.tensorPower m)).hodge.step p).map
      ((TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ) ≤
      (H.tensorPower (n+m)).hodge.step p := by
  rw [tensor_hodge_step,Submodule.map_iSup]
  refine iSup_le fun a => ?_
  rw [← Submodule.map_comp]
  change (tensorSubspace ((H.tensorPower n).hodge.step a)
    ((H.tensorPower m).hodge.step (p-a))).map (fieldTensorPowerMulComplex n m) ≤ _
  rw [H.tensorPower_hodge_step n a,H.tensorPower_hodge_step m (p-a),
    tensorSubspace_iSup_left,Submodule.map_iSup]
  refine iSup_le fun r => ?_
  rw [tensorSubspace_iSup_left,Submodule.map_iSup]
  refine iSup_le fun hr => ?_
  rw [tensorSubspace_iSup_right,Submodule.map_iSup]
  refine iSup_le fun s => ?_
  rw [tensorSubspace_iSup_right,Submodule.map_iSup]
  refine iSup_le fun hs => ?_
  rw [tensorSubspace,TensorProduct.range_mapIncl,Submodule.map_map₂]
  apply Submodule.map₂_le.mpr
  intro x hx y hy
  exact (H.tensorPower (n+m)).hodge.antitone (by omega)
    (H.tensorPowerMul_multi_mem n m r s x hx y hy)

/-- Concrete multiplication in the actual rational tensor algebra is a pure Hodge morphism. -/
def tensorPowerMultiplication (H : FieldPureHodgeStructure K V k) (n m : ℕ) :
    FieldPureHodgeMorphism ((H.tensorPower n).tensor (H.tensorPower m))
      ((H.tensorPower (n+m)).reweight (by push_cast; ring)) where
  linear := (TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap
  preserves := by
    intro p
    simpa only [reweight_hodge_step] using H.tensorPowerMul_preserves n m p


end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
