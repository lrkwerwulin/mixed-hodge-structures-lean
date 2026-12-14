import CodexAIGCRealFieldTensorComparison
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RealHodgeStructure
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

theorem tensor_toFieldPure_component (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    {k l : ℤ} (hk : H.IsWeight k) (hl : G.IsWeight l) (p : ℤ) :
    (((H.toPure k hk).toFieldPure).tensor ((G.toPure l hl).toFieldPure)).component p (k+l-p) =
      (H.tensor G).component (p,k+l-p) := by
  rw [FieldPureHodgeStructure.component_on_weight _ _ _ (by omega),
    tensor_toFieldPure_hodge_step,tensor_toFieldPure_hodge_step,
    RealFieldPureBridge.conjugate_submodule_eq]
  rw [← toPure_component (H.tensor G) (k+l) (H.tensor_isWeight G hk hl) p (k+l-p)]
  rw [RealPureHodgeStructure.component_on_weight _ _ _ (by omega),
    toPure_hodge_step,toPure_hodge_step]

theorem tensor_toFieldPure_weil (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    {k l : ℤ} (hk : H.IsWeight k) (hl : G.IsWeight l) :
    (((H.toPure k hk).toFieldPure).tensor ((G.toPure l hl).toFieldPure)).weilOperator =
      (H.tensor G).realWeilEquiv.toLinearMap.baseChange ℂ := by
  apply (((H.toPure k hk).toFieldPure).tensor ((G.toPure l hl).toFieldPure)).linearMap_ext_components
  intro p x
  have hx : (x : RealComplexification.Carrier (V ⊗[ℝ] U)) ∈
      (H.tensor G).component (p,k+l-p) :=
    (H.tensor_toFieldPure_component G hk hl p).le x.property
  rw [FieldPureHodgeStructure.weilOperator_apply]
  exact ((H.tensor G).realWeilEquiv_component p (k+l-p) ⟨x,hx⟩).symm
end CodexAIGC.MixedHodge.RealHodgeStructure