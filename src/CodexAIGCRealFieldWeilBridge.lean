import CodexAIGCRealFieldPureBridge
import CodexAIGCFieldWeilOperator
import CodexAIGCCoefficientPureCriterion
import CodexAIGCRealMultiweightTorusNaturality
noncomputable section
namespace CodexAIGC.MixedHodge.RealHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The two independently constructed Weil operators agree by their actual
Hodge characters and the proved internal decomposition. -/
theorem toFieldPure_weilOperator (H : RealHodgeStructure V) (k : ℤ) (hk : H.IsWeight k) :
    (H.toPure k hk).toFieldPure.weilOperator = H.realWeilEquiv.toLinearMap.baseChange ℂ := by
  apply ((H.toPure k hk).toFieldPure).linearMap_ext_components
  intro p x
  have hx : (x : RealComplexification.Carrier V) ∈ H.component (p,k-p) := by
    have he : (H.toPure k hk).toFieldPure.component p (k-p) = H.component (p,k-p) := by
      rw [RealPureHodgeStructure.toFieldPure_component,toPure_component]
    exact he.le x.property
  rw [FieldPureHodgeStructure.weilOperator_apply]
  exact (H.realWeilEquiv_component p (k-p) ⟨x,hx⟩).symm
end CodexAIGC.MixedHodge.RealHodgeStructure