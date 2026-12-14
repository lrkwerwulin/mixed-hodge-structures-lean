import CodexAIGCCochainDirectSumIsomorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory HomologicalComplex
open scoped DirectSum
variable {K : Type u} [Field K] {I J : Type u} [DecidableEq I] [DecidableEq J]
variable (C : I → CochainComplex (ModuleCat.{u} K) ℤ) (e : I ≃ J)
def reindexInv : complex (fun j => C (e.symm j)) ⟶ complex C :=
  desc (fun j => C (e.symm j)) (fun j => inclusion C (e.symm j))
def reindexTermEquiv (n : ℤ) : (complex C).X n ≃ₗ[K] (complex (fun j => C (e.symm j))).X n :=
  DirectSum.lequivCongrLeft K e

theorem reindexInv_term (n : ℤ) :
    ((reindexInv C e).f n).hom = (reindexTermEquiv C e n).symm.toLinearMap := by
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro x
  change ((desc (fun j => C (e.symm j)) (fun j => inclusion C (e.symm j))).f n).hom
    (DirectSum.lof K J (fun j => (C (e.symm j)).X n) j x) =
    (reindexTermEquiv C e n).symm (DirectSum.lof K J (fun j => (C (e.symm j)).X n) j x)
  rw [desc_lof]
  exact (DirectSum.lequivCongrLeft_symm_lof (R := K) (M := fun i => (C i).X n) (h := e) (k := j) (x := x)).symm

def reindexComplexIso : complex C ≅ complex (fun j => C (e.symm j)) :=
  Hom.isoOfComponents (fun n => (reindexTermEquiv C e n).toModuleIso) (by
    intro n m hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((complex (fun j => C (e.symm j))).d n m).hom (reindexTermEquiv C e n x) =
      reindexTermEquiv C e m (((complex C).d n m).hom x)
    apply (reindexTermEquiv C e m).symm.injective
    have hg := congrArg ModuleCat.Hom.hom ((reindexInv C e).comm n m)
    change ((complex C).d n m).hom.comp ((reindexInv C e).f n).hom =
      ((reindexInv C e).f m).hom.comp ((complex (fun j => C (e.symm j))).d n m).hom at hg
    rw [reindexInv_term,reindexInv_term] at hg
    have hh := LinearMap.congr_fun hg (reindexTermEquiv C e n x)
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using! hh.symm)
theorem reindexComplexIso_subspace (n : ℤ) (S : ∀ i, Submodule K ((C i).X n)) :
    (directSumSubspace S).map ((reindexComplexIso C e).hom.f n).hom =
    directSumSubspace (fun j => S (e.symm j)) := by
  let E := reindexTermEquiv C e n
  have ht : (directSumSubspace (fun j => S (e.symm j))).map E.symm.toLinearMap = directSumSubspace S := by
    rw [directSumSubspace_eq_iSup,Submodule.map_iSup]
    have hl (j : J) : E.symm.toLinearMap.comp
        (DirectSum.lof K J (fun j => (C (e.symm j)).X n) j) =
        DirectSum.lof K I (fun i => (C i).X n) (e.symm j) := by
      apply LinearMap.ext
      intro x
      exact DirectSum.lequivCongrLeft_symm_lof (R := K) (M := fun i => (C i).X n) (h := e) (k := j) (x := x)
    simp only [← Submodule.map_comp,hl]
    simpa only [directSumSubspace_eq_iSup] using! Equiv.iSup_comp (g := fun i : I => (S i).map (DirectSum.lof K I (fun i => (C i).X n) i)) e.symm
  exact (Submodule.map_symm_eq_iff E).mp ht
end CodexAIGC.MixedHodge.CochainDirectSum