import CodexAIGCFieldPureTensor
import CodexAIGCFieldWeilOperator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge.FieldPureHodgeStructure
open FieldComplexification
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k l : ℤ}
theorem tensor_weil_on_components (H : FieldPureHodgeStructure K V k)
    (G : FieldPureHodgeStructure K U l) (p q : ℤ)
    (x : H.component p (k-p)) (y : G.component q (l-q)) :
    FieldTensor.tensorComplexificationEquiv ((H.tensor G).weilOperator
      (FieldTensor.tensorComplexificationEquiv.symm ((x:Carrier (K:=K) V) ⊗ₜ[ℂ] (y:Carrier (K:=K) U)))) =
        (H.weilOperator x) ⊗ₜ[ℂ] (G.weilOperator y) := by
  have hm : FieldTensor.tensorComplexificationEquiv.symm
      ((x:Carrier (K:=K) V) ⊗ₜ[ℂ] (y:Carrier (K:=K) U)) ∈
        (H.tensor G).component (p+q) (k+l-(p+q)) := by
    rw [H.tensor_component G]
    have hi : (tensorSubspace (H.component p (k-p)) (G.component q (l-q))).map
        FieldTensor.tensorComplexificationEquiv.symm.toLinearMap ≤
          ⨆ i : ℤ × ℤ, ⨆ (_ : i.1+i.2=p+q),
            (tensorSubspace (H.component i.1 (k-i.1)) (G.component i.2 (l-i.2))).map
              FieldTensor.tensorComplexificationEquiv.symm.toLinearMap :=
      le_iSup_of_le (p,q) (le_iSup_of_le rfl le_rfl)
    exact hi ⟨(x:Carrier (K:=K) V) ⊗ₜ[ℂ] (y:Carrier (K:=K) U),⟨x ⊗ₜ[ℂ] y,rfl⟩,rfl⟩
  rw [(H.tensor G).weilOperator_apply (p+q)
    ⟨FieldTensor.tensorComplexificationEquiv.symm ((x:Carrier (K:=K) V) ⊗ₜ[ℂ] (y:Carrier (K:=K) U)),hm⟩]
  rw [map_smul,LinearEquiv.apply_symm_apply,H.weilOperator_apply,G.weilOperator_apply]
  rw [← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,← zpow_add₀ Complex.I_ne_zero]
  congr 2
  omega

theorem tensor_weil_comparison (H : FieldPureHodgeStructure K V k)
    (G : FieldPureHodgeStructure K U l) :
    (FieldTensor.tensorComplexificationEquiv.toLinearMap.comp
      ((H.tensor G).weilOperator.comp FieldTensor.tensorComplexificationEquiv.symm.toLinearMap)) =
        TensorProduct.map H.weilOperator G.weilOperator := by
  apply TensorProduct.ext'
  intro x y
  change FieldTensor.tensorComplexificationEquiv ((H.tensor G).weilOperator
    (FieldTensor.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y))) =
      (H.weilOperator x) ⊗ₜ[ℂ] (G.weilOperator y)
  obtain ⟨z,rfl⟩ := H.decompositionEquiv.surjective x
  induction z using DirectSum.induction_on with
  | zero => simp
  | of p v =>
    obtain ⟨t,rfl⟩ := G.decompositionEquiv.surjective y
    induction t using DirectSum.induction_on with
    | zero => simp
    | of q w =>
      simpa only [H.decompositionEquiv_of,G.decompositionEquiv_of] using
        tensor_weil_on_components H G p q v w
    | add t s ht hs => simp only [map_add,TensorProduct.tmul_add,ht,hs]
  | add z t hz ht => simp only [map_add,TensorProduct.add_tmul,hz,ht]
end CodexAIGC.MixedHodge.FieldPureHodgeStructure