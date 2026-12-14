import CodexAIGCGenericSpectralFiltrations
import CodexAIGCBifilteredWeightSplitting

/-! Prepared, unverified actual E0 filtration comparison over any field.
This is an equality between the true spectral quotient and induced GrW F,
with no Hodge, finite-dimensionality, or differential strictness premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem eZeroDirectFiltration_map (a n p : ℤ) :
    ((C.pageDirectFiltration 0 a n).step p).map
      (C.toWeightedCochainComplex.eZeroEquiv a n).toLinearMap =
    (BifilteredWeightSplitting.gradedHodge (C.weight n) (C.filtration n) a).step p := by
  apply le_antisymm
  · rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨⟨x.val,?_⟩,hx,?_⟩
    · have hle : C.toWeightedCochainComplex.spectralCycles 0 a n ≤ (C.weight n).step a :=
        le_of_eq (C.toWeightedCochainComplex.spectralCycles_zero a n)
      exact hle x.property
    · exact (C.toWeightedCochainComplex.eZeroMap_class a n x).symm
  · rintro y ⟨x,hx,rfl⟩
    let v : C.toWeightedCochainComplex.spectralCycles 0 a n := ⟨x.val,by
      rw [C.toWeightedCochainComplex.spectralCycles_zero]
      exact x.property⟩
    refine ⟨gradedClass (C.toWeightedCochainComplex.spectralCycles 0 a n)
      (C.toWeightedCochainComplex.spectralBoundaries 0 a n) v,⟨v,hx,rfl⟩,?_⟩
    exact C.toWeightedCochainComplex.eZeroMap_class a n v

end CodexAIGC.MixedHodge.BifilteredCochainComplex