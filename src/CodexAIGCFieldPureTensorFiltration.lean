import CodexAIGCFieldPureTensor
import CodexAIGCPureTensorFiltration
noncomputable section
namespace CodexAIGC.MixedHodge.FieldPureHodgeStructure
open FieldComplexification
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k l : ℤ}
private theorem tensor_components_le_step (H : FieldPureHodgeStructure K V k) (G : FieldPureHodgeStructure K U l)
    (a b : ℤ) :
    (tensorSubspace (H.component a (k-a)) (G.component b (l-b))).map
      FieldTensor.tensorComplexificationEquiv.symm.toLinearMap ≤ (H.tensor G).hodge.step (a+b) := by
  have hc : (tensorSubspace (H.component a (k-a)) (G.component b (l-b))).map
      FieldTensor.tensorComplexificationEquiv.symm.toLinearMap ≤ (H.tensor G).component (a+b) (k+l-(a+b)) := by
    rw [tensor_component]
    exact le_iSup_of_le (a,b) (le_iSup_of_le rfl le_rfl)
  exact hc.trans ((H.tensor G).component_le_step (a+b) (k+l-(a+b)))

/-- The actual tensor Hodge filtration is the convolution of the two actual filtrations. -/
theorem tensor_hodge_step (H : FieldPureHodgeStructure K V k) (G : FieldPureHodgeStructure K U l) (p : ℤ) :
    (H.tensor G).hodge.step p = ⨆ a : ℤ,
      (tensorSubspace (H.hodge.step a) (G.hodge.step (p-a))).map
        FieldTensor.tensorComplexificationEquiv.symm.toLinearMap := by
  apply le_antisymm
  · rw [(H.tensor G).step_eq_iSup_components p]
    refine iSup_le fun r => ?_
    rw [tensor_component]
    refine iSup_le fun i => iSup_le fun hi => ?_
    have hG : G.component i.2 (l-i.2) ≤ G.hodge.step (p-i.1) :=
      (G.component_le_step i.2 (l-i.2)).trans (G.hodge.antitone (by have := r.property; omega))
    refine (Submodule.map_mono (tensorSubspace_mono (H.component_le_step i.1 (k-i.1)) hG)).trans ?_
    exact le_iSup (fun a : ℤ => (tensorSubspace (H.hodge.step a) (G.hodge.step (p-a))).map
      FieldTensor.tensorComplexificationEquiv.symm.toLinearMap) i.1
  · refine iSup_le fun a => ?_
    rw [H.step_eq_iSup_components a,G.step_eq_iSup_components (p-a),tensorSubspace_iSup_left]
    simp only [tensorSubspace_iSup_right,Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun j => ?_
    exact (H.tensor_components_le_step G i.val j.val).trans
      ((H.tensor G).hodge.antitone (by have := i.property; have := j.property; omega))


end CodexAIGC.MixedHodge.FieldPureHodgeStructure
