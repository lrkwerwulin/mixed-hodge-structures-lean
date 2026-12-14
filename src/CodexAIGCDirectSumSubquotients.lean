import CodexAIGCDirectSumQuotients
import CodexAIGCGradedQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open scoped DirectSum
variable {K ι : Type*} [Field K] {V : ι → Type*}
 [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

def directSumNumeratorEquiv (P : ∀ i, Submodule K (V i)) :
    (⨁ i, P i) ≃ₗ[K] directSumSubspace P :=
  LinearEquiv.ofInjective (DirectSum.lmap (fun i => (P i).subtype))
    ((DirectSum.lmap_injective _).mpr (fun i => (P i).injective_subtype))

def directSumGradedProjection (P Q : ∀ i, Submodule K (V i)) :
    (⨁ i, P i) →ₗ[K] GradedQuotient (directSumSubspace P) (directSumSubspace Q) :=
  (gradedClass (directSumSubspace P) (directSumSubspace Q)).comp
    (directSumNumeratorEquiv P).toLinearMap

theorem directSumGradedProjection_surjective (P Q : ∀ i, Submodule K (V i)) :
    Function.Surjective (directSumGradedProjection P Q) :=
  (relativeSubspace (directSumSubspace P) (directSumSubspace Q)).mkQ_surjective.comp
    (directSumNumeratorEquiv P).surjective

theorem directSumGradedProjection_kernel (P Q : ∀ i, Submodule K (V i)) :
    LinearMap.ker (directSumGradedProjection P Q) =
      directSumSubspace (fun i => relativeSubspace (P i) (Q i)) := by
  ext x
  change gradedClass _ _ (directSumNumeratorEquiv P x)=0 ↔ _
  change Submodule.Quotient.mk (directSumNumeratorEquiv P x)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change DirectSum.lmap (fun i => (P i).subtype) x ∈ directSumSubspace Q ↔ _
  simp only [directSumSubspace,DirectSum.range_lmap,Submodule.mem_comap,Submodule.mem_pi,
    Set.mem_univ,forall_const,Submodule.range_subtype,DirectSum.coeFnLinearMap_apply,
    DirectSum.lmap_apply]

/-- Direct sums commute with the actual numerator/denominator subquotients. -/
def directSumGradedEquiv (P Q : ∀ i, Submodule K (V i)) :
    (⨁ i, GradedQuotient (P i) (Q i)) ≃ₗ[K]
      GradedQuotient (directSumSubspace P) (directSumSubspace Q) :=
  (directSumQuotientEquiv (fun i => relativeSubspace (P i) (Q i))).symm.trans
    ((Submodule.quotEquivOfEq _ _ (directSumGradedProjection_kernel P Q).symm).trans
      ((directSumGradedProjection P Q).quotKerEquivOfSurjective
        (directSumGradedProjection_surjective P Q)))
theorem directSumGradedEquiv_class (P Q : ∀ i, Submodule K (V i)) (x : ⨁ i, P i) :
    directSumGradedEquiv P Q
      (directSumQuotientMap (fun i => relativeSubspace (P i) (Q i)) x) =
      directSumGradedProjection P Q x := by
  rw [← directSumQuotientEquiv_class]
  simp only [directSumGradedEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

variable [DecidableEq ι]
theorem directSumGradedEquiv_lof_class (P Q : ∀ i, Submodule K (V i)) (i : ι) (x : P i) :
    directSumGradedEquiv P Q
      (DirectSum.lof K ι (fun i => GradedQuotient (P i) (Q i)) i (gradedClass (P i) (Q i) x)) =
      gradedClass (directSumSubspace P) (directSumSubspace Q)
        (directSumNumeratorEquiv P (DirectSum.lof K ι (fun i => P i) i x)) := by
  have h := directSumGradedEquiv_class P Q (DirectSum.lof K ι (fun i => P i) i x)
  simpa only [directSumQuotientMap,DirectSum.lmap_lof,directSumGradedProjection,
    LinearMap.comp_apply,LinearEquiv.coe_coe] using! h
end CodexAIGC.MixedHodge
