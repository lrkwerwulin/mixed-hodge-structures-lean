import CodexAIGCCochainTensorHomotopy
import CodexAIGCCochainTensorDifferential
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory Limits HomologicalComplex
open scoped DirectSum TensorProduct
variable {K : Type u} [Field K]

def zeroDifferentialHomologyIso (C : CochainComplex (ModuleCat.{u} K) ℤ)
    (h : ∀ i j, C.d i j=0) (n : ℤ) : C.homology n ≅ C.X n :=
  C.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofZeros (C.sc' (n-1) n (n+1))
      (h (n-1) n) (h n (n+1))).left.homologyIso

theorem tensor_d_eq_zero (C D : CochainComplex (ModuleCat.{u} K) ℤ)
    (hC : ∀ i j, C.d i j=0) (hD : ∀ i j, D.d i j=0) (n m : ℤ) :
    (complex C D).d n m=0 := by
  by_cases hnm : n+1=m
  · subst m
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change ιTensorObj C D i j n hij ≫ (complex C D).d n (n+1)=_
    rw [inclusion_d C D i j n hij,hC,hD]
    simp
  · exact (complex C D).shape n m hnm

variable (C D : BifilteredCochainComplex.{u} K)

def cohomologyTensorHomotopyEquiv (hC : C.DifferentialStrict) (hD : D.DifferentialStrict) :
    HomotopyEquiv (complex C.complex D.complex)
      (complex C.cohomologyZeroComplex D.cohomologyZeroComplex) :=
  tensorHomotopyEquiv (C.cohomologyHomotopyEquiv hC) (D.cohomologyHomotopyEquiv hD)

/-- Actual tensor cohomology is the direct sum of the tensor products of actual cohomologies.
The strict differential hypotheses are exactly the inputs used for filtered contraction. -/
def kunnethEquiv (hC : C.DifferentialStrict) (hD : D.DifferentialStrict) (n : ℤ) :
    (complex C.complex D.complex).homology n ≃ₗ[K]
      ⨁ ij : DegreeIndex n, C.complex.homology ij.val.1 ⊗[K] D.complex.homology ij.val.2 :=
  ((cohomologyTensorHomotopyEquiv C D hC hD).toHomologyIso n).toLinearEquiv.trans
    ((zeroDifferentialHomologyIso (complex C.cohomologyZeroComplex D.cohomologyZeroComplex)
      (tensor_d_eq_zero _ _ (fun _ _ => rfl) (fun _ _ => rfl)) n).toLinearEquiv.trans
        (coordinates C.cohomologyZeroComplex D.cohomologyZeroComplex n))

end CodexAIGC.MixedHodge.CochainTensor
