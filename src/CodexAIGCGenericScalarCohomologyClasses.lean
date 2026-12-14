import CodexAIGCGenericScalarGradedCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarCohomologyNumeratorEquiv (C : BoundedWeightedCochain K) (a n : ℤ) :
    ((scalarComplex C).weighted.cohomologyWeight n).step a ≃ₗ[ℂ]
      ℂ ⊗[K] ((C.weighted.cohomologyWeight n).step a) :=
  ((LinearEquiv.cast (R:=ℂ) (M:=fun P : Submodule ℂ ((scalarComplex C).weighted.complex.homology n) => P)
    (scalarCohomology_weight_comap C a n)).trans
    ((scalarCohomologyTensorEquiv C n).ofSubmodule'
      (((C.weighted.cohomologyWeight n).step a).baseChange ℂ))).trans
    (Submodule.toBaseChange.toLinearEquiv ℂ ((C.weighted.cohomologyWeight n).step a)).symm

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomologyNumeratorEquiv_embedding (C : BoundedWeightedCochain K) (a n : ℤ)
    (x : ((scalarComplex C).weighted.cohomologyWeight n).step a) :
    (((C.weighted.cohomologyWeight n).step a).subtype.baseChange ℂ)
      (scalarCohomologyNumeratorEquiv C a n x) = scalarCohomologyTensorEquiv C n x.val := by
  let t := Submodule.toBaseChange.toLinearEquiv ℂ ((C.weighted.cohomologyWeight n).step a)
  let cx := LinearEquiv.cast (R:=ℂ)
    (M:=fun P : Submodule ℂ ((scalarComplex C).weighted.complex.homology n) => P)
    (scalarCohomology_weight_comap C a n) x
  have ht := congrArg Subtype.val (t.apply_symm_apply
    ((scalarCohomologyTensorEquiv C n).ofSubmodule'
      (((C.weighted.cohomologyWeight n).step a).baseChange ℂ) cx))
  exact ht.trans (congrArg (scalarCohomologyTensorEquiv C n)
    (subspaceCast_val _ _ (scalarCohomology_weight_comap C a n) x))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomologyGradedEquiv_class (C : BoundedWeightedCochain K) (a n : ℤ)
    (x : ((scalarComplex C).weighted.cohomologyWeight n).step a) :
    scalarCohomologyGradedEquiv C a n (gradedClass _ _ x) =
      FieldAmbientGraded.complexGradedProjection ((C.weighted.cohomologyWeight n).step a)
        ((C.weighted.cohomologyWeight n).step (a-1)) (scalarCohomologyNumeratorEquiv C a n x) := by
  let P := (C.weighted.cohomologyWeight n).step a
  let Q := (C.weighted.cohomologyWeight n).step (a-1)
  let e := scalarCohomologyTensorEquiv C n
  let cx := LinearEquiv.cast (R:=ℂ)
    (M:=fun S : Submodule ℂ ((scalarComplex C).weighted.complex.homology n) => S)
    (scalarCohomology_weight_comap C a n) x
  let y := e.ofSubmodule' (P.baseChange ℂ) cx
  let t := Submodule.toBaseChange.toLinearEquiv ℂ P
  have ht : t (scalarCohomologyNumeratorEquiv C a n x) = y := t.apply_symm_apply y
  change FieldAmbientGraded.ambientGradedComparison P Q
    ((C.weighted.cohomologyWeight n).monotone (by omega))
    (QuotientTransport.comapGradedEquiv (P.baseChange ℂ) (Q.baseChange ℂ) e
      (subspacePairCast _ _ _ _ (scalarCohomology_weight_comap C a n)
        (scalarCohomology_weight_comap C (a-1) n) (gradedClass _ _ x))) = _
  rw [subspacePairCast_class,QuotientTransport.comapGradedEquiv_class]
  exact (congrArg (fun z => FieldAmbientGraded.ambientGradedComparison P Q
    ((C.weighted.cohomologyWeight n).monotone (by omega))
    (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ) z)) ht.symm).trans
    (FieldAmbientGraded.ambientGradedComparison_class P Q
      ((C.weighted.cohomologyWeight n).monotone (by omega)) (scalarCohomologyNumeratorEquiv C a n x))

end CodexAIGC.MixedHodge.BoundedWeightedCochain