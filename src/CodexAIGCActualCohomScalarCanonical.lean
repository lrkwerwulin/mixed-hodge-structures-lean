import CodexAIGCActualCohomScalarF
import CodexAIGCActualCohomScalarCycles
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.ActualCohomScalarF
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})
def scalarComplexIso : C.complexifiedComplex ≅
    ((scalarFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj C.complex) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) (by
    intro i j hij
    apply ModuleCat.hom_ext
    rfl)
def scalarCohomologyEquiv (n : ℤ) : C.complexifiedComplex.homology n ≃ₗ[ℂ]
    Carrier (C.complex.homology n) :=
  (((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℂ) (ComplexShape.up ℤ) n).mapIso
      (scalarComplexIso C)) ≪≫ mappedCohomologyIso scalarFunctor C.complex n).toLinearEquiv
end CodexAIGC.MixedHodge.ActualCohomScalarF