import CodexAIGCFieldMixedTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldMixedMapTransport
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

def push (H : FieldMixedHodgeStructure K V) (e : V ≃ₗ[K] U) : FieldMixedHodgeStructure K U := by
  let ec := e.baseChange K ℂ V U
  have hec : Function.Surjective (e.toLinearMap.baseChange ℂ) := by
    change Function.Surjective ec
    exact ec.surjective
  let W := H.weight.map e.toLinearMap e.surjective
  let F := H.hodge.map (e.toLinearMap.baseChange ℂ) hec
  let T := H.transport e.symm
  have hw : W = T.weight := by
    dsimp [W, T, FieldMixedHodgeStructure.transport, IncreasingFiltration.map, IncreasingFiltration.comap]
    congr 1
    funext n
    exact Submodule.map_equiv_eq_comap_symm e _
  have hf : F = T.hodge := by
    dsimp [F, T, FieldMixedHodgeStructure.transport, DecreasingFiltration.map, DecreasingFiltration.comap]
    congr 1
    funext p
    rw [← LinearEquiv.coe_baseChange, ← LinearEquiv.coe_baseChange,
      LinearEquiv.baseChange_symm, Submodule.map_equiv_eq_comap_symm]
  refine ⟨W, F, ?_⟩
  rw [hw, hf]
  exact T.graded_pure

end CodexAIGC.MixedHodge.FieldMixedMapTransport
