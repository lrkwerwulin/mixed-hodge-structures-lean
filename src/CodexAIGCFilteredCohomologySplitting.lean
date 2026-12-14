import CodexAIGCFilteredCochainSplitting
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def cycleFiltration (n : ℤ) :
    DecreasingFiltration K (C.toWeightedCochainComplex.cochainCycles n) :=
  (C.filtration n).restrict _

def cohomologyFiltration (n : ℤ) : DecreasingFiltration K (C.complex.homology n) :=
  (C.cycleFiltration n).map (C.toWeightedCochainComplex.cohomologyProjection n)
    (C.toWeightedCochainComplex.cohomologyProjection_surjective n)

theorem cohomologyProjection_strict (n p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (C.toWeightedCochainComplex.cohomologyProjection n)
      ((C.cycleFiltration n).step p) ((C.cohomologyFiltration n).step p) := by
  unfold CodexAIGC.FilteredLinearMap.Strict
  rw [LinearMap.range_eq_top.mpr (C.toWeightedCochainComplex.cohomologyProjection_surjective n),
    top_inf_eq]
  rfl

def cohomologySection (n : ℤ) :
    C.complex.homology n →ₗ[K] C.toWeightedCochainComplex.cochainCycles n :=
  DecreasingFiltration.filteredSection (C.cycleFiltration n) (C.cohomologyFiltration n)
    (C.toWeightedCochainComplex.cohomologyProjection n)
    (C.toWeightedCochainComplex.cohomologyProjection_surjective n)
    (C.cohomologyProjection_strict n)

theorem cohomologySection_rightInverse (n : ℤ) :
    (C.toWeightedCochainComplex.cohomologyProjection n).comp (C.cohomologySection n)=LinearMap.id :=
  DecreasingFiltration.filteredSection_rightInverse _ _ _ _ _

theorem cohomologySection_preserves (n p : ℤ) :
    ((C.cohomologyFiltration n).step p).map (C.cohomologySection n) ≤
      (C.cycleFiltration n).step p :=
  DecreasingFiltration.filteredSection_preserves _ _ _ _ _ p

def cohomologyInclusion (n : ℤ) : C.complex.homology n →ₗ[K] C.complex.X n :=
  (C.toWeightedCochainComplex.cochainCycles n).subtype.comp (C.cohomologySection n)

def cohomologyRetraction (hd : C.DifferentialStrict) (n : ℤ) :
    C.complex.X n →ₗ[K] C.complex.homology n :=
  (C.toWeightedCochainComplex.cohomologyProjection n).comp (C.cycleProjection hd n)

theorem cycleProjection_cycle (hd : C.DifferentialStrict) (n : ℤ)
    (x : C.toWeightedCochainComplex.cochainCycles n) : C.cycleProjection hd n x.val=x := by
  apply Subtype.ext
  rw [C.cycleProjection_val]
  have hx : (C.complex.d n (n+1)).hom.rangeRestrict x.val=0 := Subtype.ext x.property
  rw [hx,map_zero,sub_zero]

theorem cohomologyRetraction_inclusion (hd : C.DifferentialStrict) (n : ℤ) :
    (C.cohomologyRetraction hd n).comp (C.cohomologyInclusion n)=LinearMap.id := by
  ext x
  change C.toWeightedCochainComplex.cohomologyProjection n
    (C.cycleProjection hd n (C.cohomologySection n x).val)=x
  rw [C.cycleProjection_cycle]
  exact LinearMap.congr_fun (C.cohomologySection_rightInverse n) x

theorem cohomologyInclusion_preserves (n p : ℤ) :
    ((C.cohomologyFiltration n).step p).map (C.cohomologyInclusion n) ≤
      (C.filtration n).step p := by
  rintro y ⟨x,hx,rfl⟩
  exact C.cohomologySection_preserves n p ⟨x,hx,rfl⟩

theorem cohomologyRetraction_preserves (hd : C.DifferentialStrict) (n p : ℤ) :
    ((C.filtration n).step p).map (C.cohomologyRetraction hd n) ≤
      (C.cohomologyFiltration n).step p := by
  rintro y ⟨x,hx,rfl⟩
  exact ⟨C.cycleProjection hd n x,C.cycleProjection_preserves hd n p ⟨x,hx,rfl⟩,rfl⟩
end CodexAIGC.MixedHodge.BifilteredCochainComplex
