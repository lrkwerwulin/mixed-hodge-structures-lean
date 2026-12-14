import CodexAIGCGenericWeightedScalarGradedNaturality
import CodexAIGCFieldCoefficientHodgeComplex

noncomputable section
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory HomologicalComplex
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C D : BoundedWeightedCochain K}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarWeightedMap_filteredQuasiIso (g : C ⟶ D) (hg : filteredQuasiIso g) :
    filteredQuasiIso (scalarWeightedMap g) := by
  intro a
  letI := Comparison.extendScalars_preservesHomology (algebraMap K ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K))
  letI : QuasiIso (g.weightGradedMap a) := hg a
  let E := (ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex (ComplexShape.up ℤ)
  have hq : QuasiIso (E.map (g.weightGradedMap a)) := inferInstance
  have hc : QuasiIso ((scalarGradedComplexIso C a).hom ≫ E.map (g.weightGradedMap a)) := by
    exact (quasiIso_iff_comp_left (scalarGradedComplexIso C a).hom
      (E.map (g.weightGradedMap a))).mpr hq
  have hcomp : QuasiIso ((scalarWeightedMap g).weightGradedMap a ≫
      (scalarGradedComplexIso D a).hom) := by
    rw [scalarGradedComplexIso_naturality]
    exact hc
  letI := hcomp
  exact quasiIso_of_comp_right ((scalarWeightedMap g).weightGradedMap a)
    (scalarGradedComplexIso D a).hom

end CodexAIGC.MixedHodge.BoundedWeightedCochain