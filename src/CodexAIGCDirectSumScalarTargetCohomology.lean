import CodexAIGCActualCochainScalarCohomologyNaturality
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory HomologicalComplex
variable {I : Type} [DecidableEq I]
variable (C : I → CochainComplex (ModuleCat ℚ) ℤ)
  (D : CochainComplex (ModuleCat ℚ) ℤ) (e : complex C ≅ D)

def scalarSumTargetIso : complex (fun i => scalarComplex (C i)) ≅ scalarComplex D :=
  (scalarComplexIso C).symm ≪≫
    ((NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso e

theorem scalarSumTargetIso_homology_square (n : ℤ) :
    HomologicalComplex.homologyMap (scalarSumTargetIso C D e).hom n ≫
      (factorScalarCohomologyIso D n).hom =
    (sumScalarCohomologyIso C n).hom ≫
      dsScalarFunctor.map (HomologicalComplex.homologyMap e.hom n) := by
  let Hn := homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n
  change Hn.map ((scalarComplexIso C).inv ≫
    (((NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map e.hom)) ≫ (factorScalarCohomologyIso D n).hom = _
  rw [Functor.map_comp, Category.assoc]
  erw [factorScalarCohomologyIso_naturality e.hom n]
  rw [←Category.assoc]
  simpa only [] using! congrArg
    (fun g => g ≫ dsScalarFunctor.map (HomologicalComplex.homologyMap e.hom n))
    (sumScalarCohomologyIso_eq_factor C n).symm

def scalarSumTargetCohomologyEquiv (n : ℤ) :
    (complex (fun i => scalarComplex (C i))).homology n ≃ₗ[ℂ]
      dsScalarFunctor.obj (D.homology n) :=
  (((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n).mapIso
    (scalarSumTargetIso C D e)).toLinearEquiv).trans
      (factorScalarCohomologyIso D n).toLinearEquiv

theorem scalarSumTargetCohomologyEquiv_eq (n : ℤ) :
    scalarSumTargetCohomologyEquiv C D e n =
    (sumScalarCohomologyIso C n).toLinearEquiv.trans
      (dsScalarFunctor.mapIso
        ((homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) n).mapIso e)).toLinearEquiv := by
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun f => f.hom x) (scalarSumTargetIso_homology_square C D e n)
end CodexAIGC.MixedHodge.CochainDirectSum