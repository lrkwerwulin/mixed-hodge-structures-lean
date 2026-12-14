import CodexAIGCCochainDirectSumCohomology
import CodexAIGCComplexCohomologyNaturality

/-! The direct-sum cohomology isomorphism is the canonical sum of the
cohomology maps induced by the actual complex inclusions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory
open scoped DirectSum
variable {K : Type u} [Field K] {I : Type u} [DecidableEq I]
variable (C : I → CochainComplex (ModuleCat.{u} K) ℤ)

def sumInclusionNatTrans (i : I) :
    (evaluation (Discrete I) (ModuleCat.{u} K)).obj (Discrete.mk i) ⟶
      DirectSumFunctor.sumFunctor where
  app F := DirectSumFunctor.inclusion F i
  naturality {_ _} f := (DirectSumFunctor.inclusion_naturality f i).symm

theorem sumInclusion_complex (i : I) :
    (evaluationComplexIso C i).inv ≫
      ((sumInclusionNatTrans (K := K) i).mapHomologicalComplex (ComplexShape.up ℤ)).app
        (familyComplex C) ≫ (sumComplexIso C).hom = inclusion C i := by
  ext n
  rfl

omit [DecidableEq I] in
theorem familyCohomologyIso_inv_app (n : ℤ) (i : I) :
    (familyCohomologyIso C n).inv.app (Discrete.mk i) =
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).map
        (evaluationComplexIso C i).inv ≫
      (mappedCohomologyIso
        ((evaluation (Discrete I) (ModuleCat.{u} K)).obj (Discrete.mk i))
        (familyComplex C) n).hom := rfl

theorem cohomologyIso_inclusion (n : ℤ) (i : I) :
    DirectSumFunctor.inclusion (Discrete.functor (fun j => (C j).homology n)) i ≫
      (cohomologyIso C n).hom = HomologicalComplex.homologyMap (inclusion C i) n := by
  have hν := mappedCohomologyIso_natTrans (ComplexShape.up ℤ)
    (sumInclusionNatTrans (K := K) i) (familyComplex C) n
  have he :
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).map
        (evaluationComplexIso C i).inv = 𝟙 ((C i).homology n) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).map_id _
  have hs :
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).map
        (sumComplexIso C).hom = 𝟙 ((complex C).homology n) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).map_id _
  simp only [cohomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, DirectSumFunctor.inclusion_naturality, Category.assoc,
    familyCohomologyIso_inv_app]
  rw [he, hs]
  simp only [Category.assoc]
  exact hν.symm

theorem cohomologyLinearEquiv_lof (n : ℤ) (i : I) (x : (C i).homology n) :
    cohomologyLinearEquiv C n (DirectSum.lof K I (fun j => (C j).homology n) i x) =
      (HomologicalComplex.homologyMap (inclusion C i) n).hom x :=
  congrArg (fun f => f.hom x) (cohomologyIso_inclusion C n i)

end CodexAIGC.MixedHodge.CochainDirectSum
