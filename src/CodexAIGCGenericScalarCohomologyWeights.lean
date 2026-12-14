import CodexAIGCGenericScalarWeightSubcomplex
import CodexAIGCNativeScalarRange
import CodexAIGCGenericHomologyComparison
import CodexAIGCComplexCohomologyFunctor
import CodexAIGCFlatComparisonExtension

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
local instance scalarWeightCohomologyPreserves :
    (ModuleCat.extendScalars (algebraMap K ℂ)).PreservesHomology :=
  Comparison.extendScalars_preservesHomology (algebraMap K ℂ)
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomology_weight_exact (C : BoundedWeightedCochain K) (a n : ℤ) :
    (((scalarComplex C).weighted.cohomologyWeight n).step a).map
      (mappedCohomologyIso (ModuleCat.extendScalars (algebraMap K ℂ)) C.weighted.complex n).hom.hom =
    (((C.weighted.cohomologyWeight n).step a).baseChange ℂ).comap
      (NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.homology n)).toLinearMap := by
  let E := ModuleCat.extendScalars (algebraMap K ℂ)
  let σ := scalarWeightSubcomplexIso C a
  let f := C.weighted.weightInclusion a
  let fC := (scalarComplex C).weighted.weightInclusion a
  let Φ := mappedCohomologyIso E C.weighted.complex n
  let ΦW := mappedCohomologyIso E (C.weighted.weightSubcomplex a) n
  let Hn := HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n
  let eW := Hn.mapIso σ ≪≫ ΦW
  have hσ : Hn.map σ.hom ≫ HomologicalComplex.homologyMap
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map f.chainMap) n =
      HomologicalComplex.homologyMap fC.chainMap n := by
    exact (Hn.map_comp σ.hom ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map f.chainMap)).symm.trans
      (congrArg (fun g => Hn.map g) (scalarWeightSubcomplexIso_inclusion C a))
  have hn := mappedCohomologyIso_naturality E f.chainMap n
  have hs : HomologicalComplex.homologyMap fC.chainMap n ≫ Φ.hom =
      eW.hom ≫ E.map (HomologicalComplex.homologyMap f.chainMap n) := by
    calc
      _ = (Hn.map σ.hom ≫ HomologicalComplex.homologyMap
          ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map f.chainMap) n) ≫ Φ.hom :=
        congrArg (fun g => g ≫ Φ.hom) hσ.symm
      _ = Hn.map σ.hom ≫ (ΦW.hom ≫ E.map (HomologicalComplex.homologyMap f.chainMap n)) := by
        rw [Category.assoc,hn]
        rfl
      _ = _ := (Category.assoc _ _ _).symm
  have hsL : Φ.toLinearEquiv.toLinearMap.comp (fC.cohomologyLinear n) =
      (E.map (HomologicalComplex.homologyMap f.chainMap n)).hom.comp eW.toLinearEquiv.toLinearMap := by
    rw [fC.cohomologyLinear_eq_homologyMap n]
    exact ModuleCat.hom_ext_iff.mp hs
  have hr := range_map_of_equiv_square eW.toLinearEquiv Φ.toLinearEquiv
    (fC.cohomologyLinear n) (E.map (HomologicalComplex.homologyMap f.chainMap n)).hom hsL
  have hw : LinearMap.range (HomologicalComplex.homologyMap f.chainMap n).hom =
      (C.weighted.cohomologyWeight n).step a := by
    rw [← f.cohomologyLinear_eq_homologyMap n]
    exact (C.weighted.cohomologyWeight_eq_range_inclusion a n).symm
  rw [(scalarComplex C).weighted.cohomologyWeight_eq_range_inclusion a n]
  exact hr.trans (by
    rw [NativeScalarExtension.range_nativeScalar_eq_comap,hw])

end CodexAIGC.MixedHodge.BoundedWeightedCochain