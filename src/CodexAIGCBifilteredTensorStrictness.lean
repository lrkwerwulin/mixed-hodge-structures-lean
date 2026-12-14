import CodexAIGCFilteredTensorHomotopy
import CodexAIGCFilteredHomotopyStrictness
import CodexAIGCCochainTensorKunneth
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)

def tensorCohomologyHomotopy (hC : C.DifferentialStrict) (hD : D.DifferentialStrict) :
    Homotopy (𝟙 (CochainTensor.complex C.complex D.complex))
      (HomologicalComplex.tensorHom (C.retractionChainMap hC) (D.retractionChainMap hD) ≫
        HomologicalComplex.tensorHom C.inclusionChainMap D.inclusionChainMap) := by
  let h := (CochainTensor.tensorHomotopyLeft (C.cohomologyHomotopy hC) (𝟙 D.complex)).trans
    (CochainTensor.tensorHomotopyRight (C.retractionChainMap hC ≫ C.inclusionChainMap)
      (D.cohomologyHomotopy hD))
  refine { hom := h.hom, zero := h.zero, comm := ?_ }
  intro n
  have hc := h.comm n
  calc
    _ = (HomologicalComplex.tensorHom (𝟙 C.complex) (𝟙 D.complex)).f n :=
      (congrArg (fun f => f.f n) (CochainTensor.tensorHom_id (C := C.complex) (D := D.complex))).symm
    _ = dNext n h.hom+prevD n h.hom+
      (HomologicalComplex.tensorHom (C.retractionChainMap hC ≫ C.inclusionChainMap)
        (D.retractionChainMap hD ≫ D.inclusionChainMap)).f n := hc
    _ = _ := by rw [CochainTensor.tensorHom_comp]

theorem retraction_inclusion_preserves (hC : C.DifferentialStrict) (n p : ℤ) :
    ((C.filtration n).step p).map
      ((C.retractionChainMap hC ≫ C.inclusionChainMap).f n).hom ≤ (C.filtration n).step p := by
  rintro y ⟨x,hx,rfl⟩
  apply C.cohomologyInclusion_preserves n p
  exact ⟨_,C.cohomologyRetraction_preserves hC n p ⟨x,hx,rfl⟩,rfl⟩

theorem tensorCohomologyHomotopy_preserves (hC : C.DifferentialStrict) (hD : D.DifferentialStrict)
    (N M n p : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    ((C.tensorFiltration D N M n).step p).map
      ((C.tensorCohomologyHomotopy D hC hD).hom n (n-1)).hom ≤
        (C.tensorFiltration D N M (n-1)).step p := by
  have hl := tensorHomotopyLeft_preserves (C := C) (C' := C) (D := D) (D' := D)
    (C.cohomologyHomotopy hC) (𝟙 D.complex) (C.cohomologyHomotopy_preserves hC)
    (by intro j p; simp) N M N M n p
  have hr := tensorHomotopyRight_preserves (C := C) (C' := C) (D := D) (D' := D)
    (C.retractionChainMap hC ≫ C.inclusionChainMap) (D.cohomologyHomotopy hD)
    (C.retraction_inclusion_preserves hC) (D.cohomologyHomotopy_preserves hD) N M N M n p
  rintro y ⟨x,hx,rfl⟩
  change ((CochainTensor.tensorHomotopyLeft (C.cohomologyHomotopy hC) (𝟙 D.complex)).hom n (n-1)).hom x+
    ((CochainTensor.tensorHomotopyRight (C.retractionChainMap hC ≫ C.inclusionChainMap)
      (D.cohomologyHomotopy hD)).hom n (n-1)).hom x ∈ (C.tensorFiltration D N M (n-1)).step p
  exact Submodule.add_mem _ (hl ⟨x,hx,rfl⟩) (hr ⟨x,hx,rfl⟩)

/-- Strictness of the actual total tensor differential is derived from filtered contractions. -/
theorem tensor_differentialStrict (hC : C.DifferentialStrict) (hD : D.DifferentialStrict)
    (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    (C.tensor D N M).DifferentialStrict := by
  apply differentialStrict_of_filtered_homotopy (C := C.tensor D N M)
    (CochainTensor.complex C.cohomologyZeroComplex D.cohomologyZeroComplex)
    (CochainTensor.tensor_d_eq_zero _ _ (fun _ _ => rfl) (fun _ _ => rfl))
    (HomologicalComplex.tensorHom (C.retractionChainMap hC) (D.retractionChainMap hD))
    (HomologicalComplex.tensorHom C.inclusionChainMap D.inclusionChainMap)
    (C.tensorCohomologyHomotopy D hC hD)
  intro n p
  have hh := C.tensorCohomologyHomotopy_preserves D hC hD N M (n+1) p
  rw [show n+1-1=n by omega] at hh
  exact hh
end CodexAIGC.MixedHodge.BifilteredCochainComplex

