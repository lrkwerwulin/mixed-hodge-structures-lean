import CodexAIGCRealFieldWeilBridge
import CodexAIGCCoefficientHodgeTensor
import CodexAIGCFieldPureTensorFiltration
noncomputable section
namespace CodexAIGC.MixedHodge.RealHodgeStructure
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

/-- Comparison derives fixed-weight purity of the real tensor; it does not
require a tensor-purity input. -/
theorem tensor_toFieldPure_hodge_step (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    {k l : ℤ} (hk : H.IsWeight k) (hl : G.IsWeight l) (p : ℤ) :
    (((H.toPure k hk).toFieldPure).tensor ((G.toPure l hl).toFieldPure)).hodge.step p =
      (H.tensor G).hodge.step p := by
  rw [FieldPureHodgeStructure.tensor_hodge_step,RealHodgeStructure.tensor_hodge_step]
  apply iSup_congr
  intro a
  rw [RealPureHodgeStructure.toFieldPure_hodge,RealPureHodgeStructure.toFieldPure_hodge,
    RealHodgeStructure.toPure_hodge_step,RealHodgeStructure.toPure_hodge_step]
  rfl
end CodexAIGC.MixedHodge.RealHodgeStructure