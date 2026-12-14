import CodexAIGCCanonicalKunneth
import CodexAIGCCochainProjectionIndependence
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K]
def actualTensorCycle (C D : CochainComplex (ModuleCat.{u} K) ℤ)
    (n i j : ℤ) (hij : i+j=n)
    (x : (WeightedCochainComplex.actualCochainWeighted C).cochainCycles i)
    (y : (WeightedCochainComplex.actualCochainWeighted D).cochainCycles j) :
    (WeightedCochainComplex.actualCochainWeighted (complex C D)).cochainCycles n :=
  ⟨(ιTensorObj C D i j n hij).hom (x.val ⊗ₜ[K] y.val),by
    change ((complex C D).d n (n+1)).hom
      ((ιTensorObj C D i j n hij).hom (x.val ⊗ₜ[K] y.val)) = 0
    have hx : (C.d i (i+1)).hom x.val=0 := x.property
    have hy : (D.d j (j+1)).hom y.val=0 := y.property
    rw [inclusion_d_tmul,hx,hy]
    simp⟩
end CodexAIGC.MixedHodge.CochainTensor
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
theorem tensor_complex_eq_actual :
    (C.tensor D N M).complex = CochainTensor.complex C.complex D.complex := rfl
theorem tensorCycle_class_eq_actual (n i j : ℤ) (hij : i+j=n)
    (x : C.toWeightedCochainComplex.cochainCycles i)
    (y : D.toWeightedCochainComplex.cochainCycles j) :
    (C.tensor D N M).toWeightedCochainComplex.cohomologyProjection n
      (C.tensorCycle D N M n i j hij x y) =
    WeightedCochainComplex.actualCochainProjection (CochainTensor.complex C.complex D.complex) n
      (CochainTensor.actualTensorCycle C.complex D.complex n i j hij x y) := by
  rw [WeightedCochainComplex.cohomologyProjection_eq_actual]
  rfl
end CodexAIGC.MixedHodge.BifilteredCochainComplex