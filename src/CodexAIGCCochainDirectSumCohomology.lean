import CodexAIGCDirectSumFunctor
import CodexAIGCComplexCohomologyFunctor
import CodexAIGCCochainDirectSumMaps

/-! Cohomology of the actual algebraic direct-sum cochain complex.
The construction uses exactness of the coproduct functor, and applies to
arbitrary index sets and arbitrary-dimensional vector-space terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory
open scoped DirectSum
variable {K : Type u} [Field K] {I : Type u} [DecidableEq I]
variable (C : I → CochainComplex (ModuleCat.{u} K) ℤ)

def familyComplex : CochainComplex (Discrete I ⥤ ModuleCat.{u} K) ℤ where
  X n := Discrete.functor (fun i => (C i).X n)
  d n m := Discrete.natTrans (fun i => (C i.as).d n m)
  shape n m h := by
    apply NatTrans.ext
    funext i
    exact (C i.as).shape n m h
  d_comp_d' n m l _ _ := by
    apply NatTrans.ext
    funext i
    exact (C i.as).d_comp_d n m l

def sumComplexIso :
    ((DirectSumFunctor.sumFunctor (R := K) (I := I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (familyComplex C) ≅ complex C := Iso.refl _

def evaluationComplexIso (i : I) :
    (((evaluation (Discrete I) (ModuleCat.{u} K)).obj (Discrete.mk i)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (familyComplex C) ≅ C i := Iso.refl _

def familyCohomologyIso (n : ℤ) :
    (familyComplex C).homology n ≅ Discrete.functor (fun i => (C i).homology n) :=
  Discrete.natIso (fun i =>
    (mappedCohomologyIso ((evaluation (Discrete I) (ModuleCat.{u} K)).obj i)
      (familyComplex C) n).symm ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).mapIso
        (evaluationComplexIso C i.as))

def cohomologyIso (n : ℤ) :
    ModuleCat.of K (⨁ i, (C i).homology n) ≅ (complex C).homology n :=
  (DirectSumFunctor.sumFunctor (R := K) (I := I)).mapIso (familyCohomologyIso C n).symm ≪≫
    (mappedCohomologyIso (DirectSumFunctor.sumFunctor (R := K) (I := I))
      (familyComplex C) n).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).mapIso
      (sumComplexIso C)

def cohomologyLinearEquiv (n : ℤ) :
    (⨁ i, (C i).homology n) ≃ₗ[K] (complex C).homology n :=
  (cohomologyIso C n).toLinearEquiv

end CodexAIGC.MixedHodge.CochainDirectSum
