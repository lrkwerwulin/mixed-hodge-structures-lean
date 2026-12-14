import CodexAIGCCochainHomologyClasses
import CodexAIGCFilteredKunneth
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)
variable (hC : C.DifferentialStrict) (hD : D.DifferentialStrict)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
theorem filteredKunnethTermEquiv_projection (n : ℤ)
    (x : (C.tensor D N M).toWeightedCochainComplex.cochainCycles n) :
    C.filteredKunnethTermEquiv D hC hD N M n
      ((C.tensor D N M).toWeightedCochainComplex.cohomologyProjection n x) =
    ((HomologicalComplex.tensorHom (C.retractionChainMap hC) (D.retractionChainMap hD)).f n).hom x.val := by
  let f := HomologicalComplex.tensorHom (C.retractionChainMap hC) (D.retractionChainMap hD)
  let Z := C.cohomologyTensorBifiltered D N M
  have hh := WeightedCochainComplex.actualHomologyMap_projection
    (C := (C.tensor D N M).toWeightedCochainComplex) (D := Z.toWeightedCochainComplex) f n
  have hx := congrArg (fun l => l x) hh
  change (HomologicalComplex.homologyMap f n).hom
    ((C.tensor D N M).toWeightedCochainComplex.cohomologyProjection n x) =
    Z.toWeightedCochainComplex.cohomologyProjection n
      ((WeightedCochainComplex.unfilteredMap (C := (C.tensor D N M).toWeightedCochainComplex) (D := Z.toWeightedCochainComplex) f).cochainCyclesLinear n x) at hx
  change Z.zeroFilteredHomologyEquiv _ n
    ((HomologicalComplex.homologyMap f n).hom
      ((C.tensor D N M).toWeightedCochainComplex.cohomologyProjection n x)) = _
  rw [hx,Z.zeroFilteredHomologyEquiv_projection]
  rfl
def tensorCycle (n i j : ℤ) (hij : i+j=n)
    (x : C.toWeightedCochainComplex.cochainCycles i)
    (y : D.toWeightedCochainComplex.cochainCycles j) :
    (C.tensor D N M).toWeightedCochainComplex.cochainCycles n :=
  ⟨(ιTensorObj C.complex D.complex i j n hij).hom (x.val ⊗ₜ[K] y.val),by
    change ((CochainTensor.complex C.complex D.complex).d n (n+1)).hom
      ((ιTensorObj C.complex D.complex i j n hij).hom (x.val ⊗ₜ[K] y.val))=0
    rw [CochainTensor.inclusion_d_tmul,x.property,y.property]
    simp⟩
theorem cohomologyRetraction_cycle (i : ℤ) (x : C.toWeightedCochainComplex.cochainCycles i) :
    C.cohomologyRetraction hC i x.val = C.toWeightedCochainComplex.cohomologyProjection i x := by
  exact congrArg (C.toWeightedCochainComplex.cohomologyProjection i) (C.cycleProjection_cycle hC i x)
theorem filteredKunnethTermEquiv_tensorCycle (n i j : ℤ) (hij : i+j=n)
    (x : C.toWeightedCochainComplex.cochainCycles i)
    (y : D.toWeightedCochainComplex.cochainCycles j) :
    C.filteredKunnethTermEquiv D hC hD N M n
      ((C.tensor D N M).toWeightedCochainComplex.cohomologyProjection n
        (C.tensorCycle D N M n i j hij x y)) =
    (ιTensorObj C.cohomologyZeroComplex D.cohomologyZeroComplex i j n hij).hom
      (C.toWeightedCochainComplex.cohomologyProjection i x ⊗ₜ[K]
        D.toWeightedCochainComplex.cohomologyProjection j y) := by
  rw [filteredKunnethTermEquiv_projection]
  change ((HomologicalComplex.tensorHom (C.retractionChainMap hC) (D.retractionChainMap hD)).f n).hom
    ((ιTensorObj C.complex D.complex i j n hij).hom (x.val ⊗ₜ[K] y.val)) = _
  rw [CochainTensor.tensorHom_inclusion]
  change (ιTensorObj C.cohomologyZeroComplex D.cohomologyZeroComplex i j n hij).hom
    (C.cohomologyRetraction hC i x.val ⊗ₜ[K] D.cohomologyRetraction hD j y.val) = _
  rw [cohomologyRetraction_cycle C hC i x,cohomologyRetraction_cycle D hD j y]
end CodexAIGC.MixedHodge.BifilteredCochainComplex
