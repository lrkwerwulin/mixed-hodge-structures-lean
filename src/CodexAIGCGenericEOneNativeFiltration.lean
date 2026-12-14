import CodexAIGCBifilteredWeightGradedComplex
import CodexAIGCFilteredCohomologySplitting
import CodexAIGCGenericSpectralFiltrations

/-! Prepared, unverified same-field E1/F comparison. This statement concerns
actual representatives of Z1 and the actual GrW cohomology quotient. It uses
neither differential strictness nor Hodge-complex purity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

/-- Actual E1 classes map to actual cohomology classes of GrW. -/
theorem eOneComplexHomologyIso_projection (a n : ℤ)
    (x : C.toWeightedCochainComplex.spectralCycles 1 a n) :
    (C.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom
      (gradedClass (C.toWeightedCochainComplex.spectralCycles 1 a n)
        (C.toWeightedCochainComplex.spectralBoundaries 1 a n) x) =
      (C.weightGradedFiltered a).toWeightedCochainComplex.cohomologyProjection n
        (C.toWeightedCochainComplex.cyclesOneToGradedCycles a n x) := rfl

/-- Exact native E1 direct F equals the genuine induced cohomology F of GrW. -/
theorem eOneComplexHomologyIso_filtration (a n p : ℤ) :
    ((C.pageDirectFiltration 1 a n).step p).map
      (C.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom.hom =
      ((C.weightGradedFiltered a).cohomologyFiltration n).step p := by
  apply le_antisymm
  · rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨C.toWeightedCochainComplex.cyclesOneToGradedCycles a n x,?_,?_⟩
    · change gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))
        ⟨x.val,x.property.1⟩ ∈ (BifilteredWeightSplitting.gradedHodge
          (C.weight n) (C.filtration n) a).step p
      exact ⟨⟨x.val,x.property.1⟩,hx,rfl⟩
    · exact (eOneComplexHomologyIso_projection C a n x).symm
  · rintro y ⟨z,⟨t,ht,hzt⟩,rfl⟩
    have hcycle : C.toWeightedCochainComplex.gradedDifferential a n (n+1)
        (gradedClass ((C.weight n).step a) ((C.weight n).step (a-1)) t)=0 := by
      rw [hzt]
      exact z.property
    have hd : (C.complex.d n (n+1)).hom t.val ∈ (C.weight (n+1)).step (a-1) := by
      change gradedClass ((C.weight (n+1)).step a) ((C.weight (n+1)).step (a-1))
        ⟨(C.complex.d n (n+1)).hom t.val,_⟩=0 at hcycle
      exact (Submodule.Quotient.mk_eq_zero ((C.weight (n+1)).gradedDenominator a)).mp hcycle
    let x : C.toWeightedCochainComplex.spectralCycles 1 a n := ⟨t.val,⟨t.property,hd⟩⟩
    have hxz : C.toWeightedCochainComplex.cyclesOneToGradedCycles a n x=z := by
      apply Subtype.ext
      exact hzt
    refine ⟨gradedClass (C.toWeightedCochainComplex.spectralCycles 1 a n)
      (C.toWeightedCochainComplex.spectralBoundaries 1 a n) x,⟨x,ht,rfl⟩,?_⟩
    rw [eOneComplexHomologyIso_projection,hxz]

/-- The actual E1 comparison with GrW cohomology is a filtered equivalence,
not a compatibility assumption in an MHC structure. -/
theorem eOneDirectFiltration_eq_cohomologyComap (a n p : ℤ) :
    (C.pageDirectFiltration 1 a n).step p =
      (((C.weightGradedFiltered a).cohomologyFiltration n).step p).comap
        (C.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom.hom := by
  rw [← eOneComplexHomologyIso_filtration C a n p]
  exact (Submodule.comap_map_eq_of_injective
    (C.toWeightedCochainComplex.eOneComplexHomologyIso a n).toLinearEquiv.injective
    ((C.pageDirectFiltration 1 a n).step p)).symm
end CodexAIGC.MixedHodge.BifilteredCochainComplex
