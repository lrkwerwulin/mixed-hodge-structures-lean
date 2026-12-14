import CodexAIGCTensorWeightIndexedComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type} [Field K] (C D : WeightedCochainComplex.{0} K)
  (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

theorem tensorIndexedGradedComplexIso_lof (m n a : ℤ)
    (x : (CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))).X n) :
    ((C.tensorIndexedGradedComplexIso D N M m).hom.f n).hom
      (DirectSum.lof K ℤ
        (fun a => (CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))).X n) a x) =
      C.gradedTensorMapTerm D N M a (m-a) m n (by omega) x := by
  classical
  change (C.tensorWeightGradedTotalTermEquiv D N M n m).symm
    ((DirectSum.lequivCongrLeft K (tensorWeightIndexEquiv m)).symm
      (DirectSum.lof K ℤ
        (fun a => (CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))).X n) a x)) = _
  erw [DirectSum.lequivCongrLeft_symm_lof (R:=K)
    (M:=fun ab => (C.tensorGradedFamily D m ab).X n)
    (h:=tensorWeightIndexEquiv m) (k:=a) (x:=x)]
  have he := congrArg
    (fun f => f (DirectSum.lof K (TensorWeightIndex m)
      (fun ab => (C.tensorGradedFamily D m ab).X n) ⟨(a,m-a),by change a+(m-a)=m; omega⟩ x))
    (C.tensorGradedSumMap_term_eq D N M n m)
  have hd := CochainDirectSum.desc_lof (C.tensorGradedFamily D m)
    (fun ab => C.gradedTensorMap D N M ab.val.1 ab.val.2 m ab.property)
    n ⟨(a,m-a),by change a+(m-a)=m; omega⟩ x
  exact he.symm.trans hd
end CodexAIGC.MixedHodge.WeightedCochainComplex