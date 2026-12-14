import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Isomorphisms
noncomputable section
namespace CodexAIGC.MixedHodge
open scoped DirectSum
variable {K ι : Type*} [Field K] {V : ι → Type*}
 [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

def directSumSubspace (P : ∀ i, Submodule K (V i)) : Submodule K (⨁ i, V i) :=
  LinearMap.range (DirectSum.lmap (fun i => (P i).subtype))

def directSumQuotientMap (P : ∀ i, Submodule K (V i)) :
    (⨁ i, V i) →ₗ[K] ⨁ i, V i ⧸ P i := DirectSum.lmap (fun i => (P i).mkQ)

theorem directSumQuotientMap_surjective (P : ∀ i, Submodule K (V i)) :
    Function.Surjective (directSumQuotientMap P) :=
  (DirectSum.lmap_surjective (fun i => (P i).mkQ)).mpr (fun i => (P i).mkQ_surjective)

theorem directSumQuotientMap_kernel (P : ∀ i, Submodule K (V i)) :
    LinearMap.ker (directSumQuotientMap P) = directSumSubspace P := by
  unfold directSumQuotientMap directSumSubspace
  rw [DirectSum.ker_lmap,DirectSum.range_lmap]
  simp only [Submodule.ker_mkQ,Submodule.range_subtype]

/-- Scalar-linear actual quotient/direct-sum comparison, valid for arbitrary index sets. -/
def directSumQuotientEquiv (P : ∀ i, Submodule K (V i)) :
    ((⨁ i, V i) ⧸ directSumSubspace P) ≃ₗ[K] ⨁ i, V i ⧸ P i :=
  (Submodule.quotEquivOfEq _ _ (directSumQuotientMap_kernel P).symm).trans
    ((directSumQuotientMap P).quotKerEquivOfSurjective (directSumQuotientMap_surjective P))
theorem directSumQuotientEquiv_class (P : ∀ i, Submodule K (V i)) (x : ⨁ i, V i) :
    directSumQuotientEquiv P ((directSumSubspace P).mkQ x) = directSumQuotientMap P x := by
  simp only [directSumQuotientEquiv,LinearEquiv.trans_apply,Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

variable [DecidableEq ι]
theorem directSumQuotientEquiv_lof (P : ∀ i, Submodule K (V i)) (i : ι) (x : V i) :
    directSumQuotientEquiv P ((directSumSubspace P).mkQ (DirectSum.lof K ι V i x)) =
      DirectSum.lof K ι (fun i => V i ⧸ P i) i ((P i).mkQ x) := by
  rw [directSumQuotientEquiv_class]
  exact DirectSum.lmap_lof (fun i => (P i).mkQ) i x
end CodexAIGC.MixedHodge
