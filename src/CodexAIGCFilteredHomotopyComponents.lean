import CodexAIGCFilteredCochainHomotopy
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

theorem cycleBoundaryResidualBetween_preserves (i j p : ℤ) (hij : i+1=j) :
    ((C.cycleFiltration j).step p).map (C.cycleBoundaryResidualBetween i j hij) ≤
      (((C.filtration j).restrict (LinearMap.range (C.complex.d i j).hom)).step p) := by
  rintro y ⟨x,hx,rfl⟩
  change (C.cycleBoundaryResidualBetween i j hij x).val ∈ (C.filtration j).step p
  rw [C.cycleBoundaryResidualBetween_val]
  apply Submodule.sub_mem _ hx
  apply C.cohomologyInclusion_preserves j p
  exact ⟨_,⟨x,hx,rfl⟩,rfl⟩

theorem homotopyComponent_preserves (hd : C.DifferentialStrict) (i j p : ℤ) :
    ((C.filtration i).step p).map (C.homotopyComponent hd i j).hom ≤
      (C.filtration j).step p := by
  by_cases h : j+1=i
  · simp only [homotopyComponent,dif_pos h]
    rintro y ⟨x,hx,rfl⟩
    apply C.boundarySectionBetween_preserves hd j i p h
    refine ⟨_,?_,rfl⟩
    apply C.cycleBoundaryResidualBetween_preserves j i p h
    exact ⟨_,C.cycleProjection_preserves hd i p ⟨x,hx,rfl⟩,rfl⟩
  · simp only [homotopyComponent,dif_neg h]
    change Submodule.map 0 _ ≤ _
    simp

theorem cohomologyHomotopy_preserves (hd : C.DifferentialStrict) (i j p : ℤ) :
    ((C.filtration i).step p).map ((C.cohomologyHomotopy hd).hom i j).hom ≤
      (C.filtration j).step p := C.homotopyComponent_preserves hd i j p
end CodexAIGC.MixedHodge.BifilteredCochainComplex
