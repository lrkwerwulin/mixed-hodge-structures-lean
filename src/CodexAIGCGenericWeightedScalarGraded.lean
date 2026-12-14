import CodexAIGCGenericWeightedScalarExtension
import CodexAIGCFilteredQuotientTransport

/-! Prepared, unverified true GrW scalar dictionary. The comparison is
constructed from the actual numerator and denominator quotients, with no
input compatibility square or finite-dimensionality requirement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarGradedNumeratorEquiv (C : BoundedWeightedCochain K) (a i : ℤ) :
    ((scalarComplex C).weighted.weight i).step a ≃ₗ[ℂ]
      ℂ ⊗[K] ((C.weighted.weight i).step a) :=
  ((NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i)).ofSubmodule'
    (((C.weighted.weight i).step a).baseChange ℂ)).trans
      (Submodule.toBaseChange.toLinearEquiv ℂ ((C.weighted.weight i).step a)).symm

def scalarGradedTermEquiv (C : BoundedWeightedCochain K) (a i : ℤ) :
    ((scalarComplex C).graded a).complex.X i ≃ₗ[ℂ]
      (ModuleCat.extendScalars (algebraMap K ℂ)).obj ((C.graded a).complex.X i) :=
  ((QuotientTransport.comapGradedEquiv
    (((C.weighted.weight i).step a).baseChange ℂ)
    (((C.weighted.weight i).step (a-1)).baseChange ℂ)
    (NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i))).trans
      (FieldAmbientGraded.ambientGradedComparison ((C.weighted.weight i).step a)
        ((C.weighted.weight i).step (a-1))
        ((C.weighted.weight i).monotone (by omega)))).trans
          (NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.graded a).complex.X i)).symm

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarGradedTermEquiv_class (C : BoundedWeightedCochain K) (a i : ℤ)
    (x : ((scalarComplex C).weighted.weight i).step a) :
    scalarGradedTermEquiv C a i
      (gradedClass (((scalarComplex C).weighted.weight i).step a)
        (((scalarComplex C).weighted.weight i).step (a-1)) x) =
      (NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.graded a).complex.X i)).symm
        (FieldAmbientGraded.complexGradedProjection ((C.weighted.weight i).step a)
          ((C.weighted.weight i).step (a-1)) (scalarGradedNumeratorEquiv C a i x)) := by
  let e := NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i)
  let t := Submodule.toBaseChange.toLinearEquiv ℂ ((C.weighted.weight i).step a)
  have ht : e.ofSubmodule' (((C.weighted.weight i).step a).baseChange ℂ) x =
      t (scalarGradedNumeratorEquiv C a i x) := by
    exact (t.apply_symm_apply _).symm
  change (NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.graded a).complex.X i)).symm
    (FieldAmbientGraded.ambientGradedComparison ((C.weighted.weight i).step a)
      ((C.weighted.weight i).step (a-1)) ((C.weighted.weight i).monotone (by omega))
      (gradedClass _ _ (e.ofSubmodule' _ x))) = _
  rw [ht,FieldAmbientGraded.ambientGradedComparison_class]

end CodexAIGC.MixedHodge.BoundedWeightedCochain