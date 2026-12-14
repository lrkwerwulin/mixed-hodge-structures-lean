import CodexAIGCTensorScalarComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex Complexification
namespace FilteredRationalCochainComplex

/-- Genuine complexification preserves a rational lower-support bound. -/
theorem complexified_boundedBelow (C : FilteredRationalCochainComplex.{0}) (N : ℤ)
    [C.complex.IsStrictlyGE N] : C.complexifiedComplex.IsStrictlyGE N := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  letI : Subsingleton (C.complex.X i) := ModuleCat.isZero_iff_subsingleton.mp
    (C.complex.isZero_of_isStrictlyGE N i hi)
  exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton (Carrier (C.complex.X i)))

/-- Actual F convolution transported through the genuine scalar total comparison. -/
def tensorHodge (C D : FilteredRationalCochainComplex.{0}) (N M n : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    DecreasingFiltration ℂ (Carrier ((CochainTensor.complex C.complex D.complex).X n)) := by
  letI : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
  letI : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
  exact ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration n).comap
    (C.tensorScalarCoordinates D n).toLinearMap (C.tensorScalarCoordinates D n).injective

/-- The actual rational tensor differential preserves the transported F convolution. -/
theorem tensorHodge_preserves (C D : FilteredRationalCochainComplex.{0}) (N M i j : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    (C.tensorHodge D N M i).Preserves (C.tensorHodge D N M j)
      (((CochainTensor.complex C.complex D.complex).d i j).hom.baseChange ℂ) := by
  letI : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
  letI : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
  intro p
  rintro z ⟨x,hx,rfl⟩
  change C.tensorScalarCoordinates D j
    ((((CochainTensor.complex C.complex D.complex).d i j).hom.baseChange ℂ) x) ∈
      ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration j).step p
  have hn := congrArg (fun f => f.hom x) ((C.tensorScalarComplexIso D).hom.comm i j)
  change ((CochainTensor.complex C.complexifiedComplex D.complexifiedComplex).d i j).hom
    (C.tensorScalarCoordinates D i x) =
      C.tensorScalarCoordinates D j
        ((((CochainTensor.complex C.complex D.complex).d i j).hom.baseChange ℂ) x) at hn
  rw [← hn]
  exact (C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration_preserves i j p
    ⟨C.tensorScalarCoordinates D i x,hx,rfl⟩

/-- The actual bounded-below rational tensor, with actual W and complex F convolutions.
No Hodge-complex purity, finiteness or differential strictness is assumed here. -/
def tensor (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] : FilteredRationalCochainComplex.{0} := by
  letI : C.toWeighted.complex.IsStrictlyGE N := ‹C.complex.IsStrictlyGE N›
  letI : D.toWeighted.complex.IsStrictlyGE M := ‹D.complex.IsStrictlyGE M›
  exact {
    complex := CochainTensor.complex C.complex D.complex
    weight := fun n => C.toWeighted.tensorWeight D.toWeighted N M n
    hodge := fun n => C.tensorHodge D N M n
    weight_preserves := (C.toWeighted.tensor D.toWeighted N M).weight_preserves
    hodge_preserves := fun i j => C.tensorHodge_preserves D N M i j }
end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
