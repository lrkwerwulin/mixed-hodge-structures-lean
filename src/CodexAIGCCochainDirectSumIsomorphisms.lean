import CodexAIGCCochainDirectSumCohomology
import CodexAIGCDirectSumGradedFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory HomologicalComplex
open scoped DirectSum
variable {K : Type u} [Field K] {I : Type u} [DecidableEq I]
variable (C D : I → CochainComplex (ModuleCat.{u} K) ℤ) (e : ∀ i, C i ≅ D i)
def familyComplexIso : familyComplex C ≅ familyComplex D :=
  Hom.isoOfComponents (fun n => Discrete.natIso (fun i => Hom.isoApp (e i.as) n)) (by
    intro n m hnm
    apply NatTrans.ext
    funext i
    exact (e i.as).hom.comm n m)
def complexIso : complex C ≅ complex D :=
  ((DirectSumFunctor.sumFunctor (R := K) (I := I)).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso (familyComplexIso C D e)
theorem complexIso_hom (n : ℤ) :
    ((complexIso C D e).hom.f n).hom = DirectSum.lmap (fun i => ((e i).hom.f n).hom) := rfl
theorem complexIso_inv (n : ℤ) :
    ((complexIso C D e).inv.f n).hom = DirectSum.lmap (fun i => ((e i).inv.f n).hom) := rfl
theorem complexIso_subspace (n : ℤ) (S : ∀ i, Submodule K ((C i).X n)) :
    (directSumSubspace S).map (((complexIso C D e).hom.f n).hom) =
    directSumSubspace (fun i => (S i).map ((e i).hom.f n).hom) := by
  rw [complexIso_hom]
  exact DirectSumGradedFiltration.subspace_map_lmap S _
end CodexAIGC.MixedHodge.CochainDirectSum