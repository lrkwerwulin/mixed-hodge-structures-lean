import CodexAIGCFieldPureWeightVanishing
import CodexAIGCRealFieldPureBridge
import CodexAIGCCoefficientPureCriterion

/-! Higher-to-lower weight vanishing for the actual coefficient Hodge
presentation over a field. The field hypothesis is essential to recover
the original map from real scalar extension; torsion is not discarded. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup U] [Module K U] [Module.Finite K U]

theorem fieldCoefficientHigherWeight_preserving_map_eq_zero
    (H : CoefficientHodgeStructure K V) (G : CoefficientHodgeStructure K U)
    {k l : ℤ} (hH : H.IsWeight k) (hG : G.IsWeight l)
    (f : V →ₗ[K] U) (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ))
    (hweight : l < k) : f = 0 := by
  have hr := (CoefficientHodgeMorphism.preserves_hodge_iff_real
    (H:=H) (G:=G) f).mp hf
  have he : f.baseChange ℝ = 0 := by
    apply fieldHigherWeight_preserving_map_eq_zero
      (H.realHodge.toPure k hH).toFieldPure (G.realHodge.toPure l hG).toFieldPure
      (f.baseChange ℝ) _ hweight
    simpa only [RealPureHodgeStructure.toFieldPure_hodge,
      RealHodgeStructure.toPure_hodge_step,DecreasingFiltration.Preserves] using hr
  apply LinearMap.ext
  intro x
  have ht := congrArg (fun t => t ((1 : ℝ) ⊗ₜ[K] x)) he
  apply Module.Flat.tensorProduct_mk_injective (R:=K) (M:=U) (S:=ℝ)
  simpa using ht

end CodexAIGC.MixedHodge
