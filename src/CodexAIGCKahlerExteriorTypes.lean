import CodexAIGCKahlerKahlerFormHodgeType
import CodexAIGCBasisGroupedSubspaces

/-! Actual complex exterior Hodge components are spans of the true polarized
wedge basis, grouped by their holomorphic count. Prepared for compilation. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

/-- The actual holomorphic count of an ordered wedge basis index. -/
def frameExteriorHodgeIndex (k : ℕ) (s : Set.powersetCard (Fin n × Fin 2) k) : ℤ :=
  ∑ i : Fin k, if (Set.powersetCard.ofFinEmbEquiv.symm s i).2 = 0 then 1 else 0

variable [FiniteDimensional ℝ M]

/-- The actual scalar-extended real exterior Hodge component, transported by
its proved canonical alternating comparison. -/
def complexExteriorType (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    Submodule ℂ (⋀[ℂ]^k (Carrier M)) :=
  (((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p)).map
    (exteriorComplexificationBasisEquiv b k).toLinearMap

theorem polarizedFrameBasis_hodge (b : PairedFrame n M) (a : Fin n) (j : Fin 2) :
    polarizedFrameBasis b (a,j) ∈ (framePureHodgeStructure b).toFieldPure.component
      (if j=0 then 1 else 0) (1-(if j=0 then 1 else 0)) := by
  fin_cases j
  · change polarizedFrameBasis b (a,0) ∈ (framePureHodgeStructure b).toFieldPure.component 1 0
    rw [RealPureHodgeStructure.toFieldPure_component, framePureHodgeStructure_component_one_zero,
      polarizedFrameBasis_zero]
    exact Submodule.subset_span ⟨a,rfl⟩
  · change polarizedFrameBasis b (a,1) ∈ (framePureHodgeStructure b).toFieldPure.component 0 1
    rw [RealPureHodgeStructure.toFieldPure_component, framePureHodgeStructure_component_zero_one,
      polarizedFrameBasis_one]
    exact Submodule.subset_span ⟨a,rfl⟩

theorem polarizedExteriorBasis_mem_type (b : PairedFrame n M) (k : ℕ)
    (s : Set.powersetCard (Fin n × Fin 2) k) :
    (polarizedFrameBasis b).exteriorPower k s ∈
      complexExteriorType b k (frameExteriorHodgeIndex k s) := by
  let r : Fin k → ℤ := fun i =>
    if (Set.powersetCard.ofFinEmbEquiv.symm s i).2 = 0 then 1 else 0
  let x : Fin k → Carrier M := fun i =>
    polarizedFrameBasis b (Set.powersetCard.ofFinEmbEquiv.symm s i)
  have hx : ∀ i, x i ∈ (framePureHodgeStructure b).toFieldPure.component (r i) (1-r i) := by
    intro i
    exact polarizedFrameBasis_hodge b
      (Set.powersetCard.ofFinEmbEquiv.symm s i).1 (Set.powersetCard.ofFinEmbEquiv.symm s i).2
  have h := exterior_wedge_mem_component_image b (framePureHodgeStructure b).toFieldPure k r x hx
  simpa only [complexExteriorType, frameExteriorHodgeIndex, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, Function.comp_def, mul_one] using h

/-- This is equality with the actual Hodge component, obtained from actual
component independence and the entire genuine exterior basis. -/
theorem complexExteriorType_eq_basisSpan (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    complexExteriorType b k p = basisGroupedSubspace
      ((polarizedFrameBasis b).exteriorPower k) (frameExteriorHodgeIndex k) p := by
  symm
  apply basisGroupedSubspace_eq_of_mem
  · exact LinearMap.iSupIndep_map _ (exteriorComplexificationBasisEquiv b k).injective
      (by simpa only [mul_one] using
        ((framePureHodgeStructure b).toFieldPure.exteriorPower k).components_independent)
  · exact polarizedExteriorBasis_mem_type b k

/-- The actual complex exterior Hodge components form an internal direct sum. -/
theorem complexExteriorTypes_internal (b : PairedFrame n M) (k : ℕ) :
    DirectSum.IsInternal (complexExteriorType b k) := by
  have h : complexExteriorType b k = basisGroupedSubspace
      ((polarizedFrameBasis b).exteriorPower k) (frameExteriorHodgeIndex k) := by
    funext p
    exact complexExteriorType_eq_basisSpan b k p
  rw [h]
  exact basisGroupedSubspaces_internal _ _

end CodexAIGC.MixedHodge.KahlerCovectorOperators