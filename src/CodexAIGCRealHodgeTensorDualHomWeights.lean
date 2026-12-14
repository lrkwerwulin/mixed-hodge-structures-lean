import CodexAIGCCoefficientHodgeTensor
import CodexAIGCRealHomHodgeNumbers
import CodexAIGCRealFieldTensorComparison
import CodexAIGCFieldMixedDualHelpers

/-! Actual component concentration for the literal real dual and Hom of
Definition 2.3. Prepared, pending compiler validation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RealHodgeStructure
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

theorem dual_isWeight (H : RealHodgeStructure V) {k : ℤ} (hk : H.IsWeight k) :
    H.dual.IsWeight (-k) := by
  intro i hi
  apply Submodule.finrank_eq_zero.mp
  change H.dual.hodgeNumber i.1 i.2=0
  rw [H.dual_hodgeNumber]
  have hneg : -i.1 + -i.2 ≠ k := by omega
  change Module.finrank ℂ (H.component (-i.1,-i.2))=0
  rw [hk (-i.1,-i.2) hneg]
  simp

theorem transport_isWeight (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U)
    {k : ℤ} (hk : H.IsWeight k) : (H.transport e).IsWeight k := by
  intro i hi
  change (H.component i).map (e.toLinearMap.baseChange ℂ)=⊥
  rw [hk i hi,Submodule.map_bot]

theorem hom_isWeight (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    {k l : ℤ} (hk : H.IsWeight k) (hl : G.IsWeight l) : (H.hom G).IsWeight (l-k) := by
  have ht := tensor_isWeight H.dual G (H.dual_isWeight hk) hl
  have h := (H.dual.tensor G).transport_isWeight (dualTensorHomEquiv ℝ V U) ht
  simpa only [hom,sub_eq_add_neg,add_comm] using h
/-- Same actual real dual carrier and actual filtration, not just a weight label. -/
theorem dual_toFieldPure_hodge_step (H : RealHodgeStructure V) {k : ℤ}
    (hk : H.IsWeight k) (p : ℤ) :
    ((H.toPure k hk).toFieldPure).dual.hodge.step p = H.dual.hodge.step p := by
  rw [FieldPureHodgeStructure.dual_hodge_step,RealHodgeStructure.dual_hodge_step,
    RealPureHodgeStructure.toFieldPure_hodge,RealHodgeStructure.toPure_hodge_step]
  rfl
end CodexAIGC.MixedHodge.RealHodgeStructure
