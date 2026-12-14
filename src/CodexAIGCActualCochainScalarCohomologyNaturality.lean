import CodexAIGCCochainDirectSumCohomScalarSquare
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory HomologicalComplex

theorem factorScalarCohomologyIso_naturality
    {C D : CochainComplex (ModuleCat ℚ) ℤ} (f : C ⟶ D) (n : ℤ) :
    HomologicalComplex.homologyMap
      (((NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f) n ≫
        (factorScalarCohomologyIso D n).hom =
      (factorScalarCohomologyIso C n).hom ≫
        dsScalarFunctor.map (HomologicalComplex.homologyMap f n) := by
  let Hn := homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n
  let E := CategoryTheory.NatIso.mapHomologicalComplex
    (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ)) (ComplexShape.up ℤ)
  have he := congrArg (fun g => Hn.map g) (E.inv.naturality f)
  simp only [Functor.map_comp] at he
  change Hn.map _ ≫ Hn.map ((E.app D).inv) ≫
      (mappedCohomologyIso dsScalarFunctor D n).hom =
    Hn.map ((E.app C).inv) ≫ (mappedCohomologyIso dsScalarFunctor C n).hom ≫
      dsScalarFunctor.map (HomologicalComplex.homologyMap f n)
  rw [←Category.assoc]
  erw [he]
  rw [Category.assoc]
  simpa only [Category.assoc] using! congrArg
    (fun g => Hn.map ((E.app C).inv) ≫ g)
    (mappedCohomologyIso_naturality dsScalarFunctor f n)

theorem sumScalarCohomologyIso_eq_factor {I : Type} [DecidableEq I]
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) :
    (sumScalarCohomologyIso C n).hom =
      HomologicalComplex.homologyMap (scalarComplexIso C).inv n ≫
        (factorScalarCohomologyIso (complex C) n).hom := by
  let Hn := homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n
  let E := CategoryTheory.NatIso.mapHomologicalComplex
    (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ)) (ComplexShape.up ℤ)
  change Hn.map ((scalarComplexIso C).inv ≫ (E.app (complex C)).inv) ≫
      (mappedCohomologyIso dsScalarFunctor (complex C) n).hom =
    Hn.map (scalarComplexIso C).inv ≫ Hn.map (E.app (complex C)).inv ≫
      (mappedCohomologyIso dsScalarFunctor (complex C) n).hom
  rw [Functor.map_comp, Category.assoc]
end CodexAIGC.MixedHodge.CochainDirectSum