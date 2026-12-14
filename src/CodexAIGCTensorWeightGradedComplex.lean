import CodexAIGCTensorWeightTotalCanonical
import CodexAIGCCochainDirectSumMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type} [Field K] (C D : WeightedCochainComplex.{0} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

def tensorGradedFamily (m : ℤ) (ab : TensorWeightIndex m) :=
  CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)

def tensorGradedSum (m : ℤ) := CochainDirectSum.complex (C.tensorGradedFamily D m)

def tensorGradedSumMap (m : ℤ) : C.tensorGradedSum D m ⟶ (C.tensor D N M).weightGraded m :=
  CochainDirectSum.desc (C.tensorGradedFamily D m)
    (fun ab => C.gradedTensorMap D N M ab.val.1 ab.val.2 m ab.property)

theorem tensorGradedSumMap_term_inverse (n m : ℤ) :
    (C.tensorWeightGradedTotalTermEquiv D N M n m).toLinearMap.comp
      ((C.tensorGradedSumMap D N M m).f n).hom = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro ab
  suffices hcat :
      ModuleCat.ofHom (((C.tensorWeightGradedTotalTermEquiv D N M n m).toLinearMap.comp
        ((C.tensorGradedSumMap D N M m).f n).hom).comp
          (DirectSum.lof K (TensorWeightIndex m) (fun ab => (C.tensorGradedFamily D m ab).X n) ab)) =
      ModuleCat.ofHom (LinearMap.id.comp
          (DirectSum.lof K (TensorWeightIndex m) (fun ab => (C.tensorGradedFamily D m ab).X n) ab)) by
    exact congrArg ModuleCat.Hom.hom hcat
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change C.tensorWeightGradedTotalTermEquiv D N M n m
    (((C.tensorGradedSumMap D N M m).f n).hom
      (DirectSum.lof K (TensorWeightIndex m) (fun ab => (C.tensorGradedFamily D m ab).X n) ab
        ((ιTensorObj (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) i j n hij).hom t))) =
    DirectSum.lof K (TensorWeightIndex m) (fun ab => (C.tensorGradedFamily D m ab).X n) ab
      ((ιTensorObj (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) i j n hij).hom t)
  calc
    _ = C.tensorWeightGradedTotalTermEquiv D N M n m
      (C.gradedTensorMapTerm D N M ab.val.1 ab.val.2 m n ab.property
        ((ιTensorObj (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) i j n hij).hom t)) := by
      apply congrArg (C.tensorWeightGradedTotalTermEquiv D N M n m)
      exact CochainDirectSum.desc_lof (C.tensorGradedFamily D m)
        (fun ab => C.gradedTensorMap D N M ab.val.1 ab.val.2 m ab.property) n ab _
    _ = C.tensorWeightGradedTotalTermEquiv D N M n m
      (C.gradedTensorInclusion D N M n i j ab.val.1 ab.val.2 m hij ab.property t) :=
      congrArg (C.tensorWeightGradedTotalTermEquiv D N M n m)
        (C.gradedTensorMapTerm_inclusion D N M ab.val.1 ab.val.2 m n i j ab.property hij t)
    _ = _ := C.tensorWeightGradedTotalTermEquiv_inclusion D N M n m i j ab.val.1 ab.val.2 hij ab.property t
theorem tensorGradedSumMap_term_eq (n m : ℤ) :
    ((C.tensorGradedSumMap D N M m).f n).hom =
      (C.tensorWeightGradedTotalTermEquiv D N M n m).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply (C.tensorWeightGradedTotalTermEquiv D N M n m).injective
  have h := congrArg (fun f => f x) (C.tensorGradedSumMap_term_inverse D N M n m)
  change C.tensorWeightGradedTotalTermEquiv D N M n m
    (((C.tensorGradedSumMap D N M m).f n).hom x) = x at h
  exact h.trans ((C.tensorWeightGradedTotalTermEquiv D N M n m).apply_symm_apply x).symm

def tensorWeightGradedComplexIso (m : ℤ) :
    C.tensorGradedSum D m ≅ (C.tensor D N M).weightGraded m :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (C.tensorWeightGradedTotalTermEquiv D N M n m).symm.toModuleIso)
    (by
      intro n l hnl
      have hn : (C.tensorWeightGradedTotalTermEquiv D N M n m).symm.toModuleIso.hom =
          (C.tensorGradedSumMap D N M m).f n := by
        apply ModuleCat.hom_ext
        exact (C.tensorGradedSumMap_term_eq D N M n m).symm
      have hl : (C.tensorWeightGradedTotalTermEquiv D N M l m).symm.toModuleIso.hom =
          (C.tensorGradedSumMap D N M m).f l := by
        apply ModuleCat.hom_ext
        exact (C.tensorGradedSumMap_term_eq D N M l m).symm
      rw [hn,hl]
      exact (C.tensorGradedSumMap D N M m).comm n l)
end CodexAIGC.MixedHodge.WeightedCochainComplex