import CodexAIGCActualCohomScalarCanonicalComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.ActualCohomScalarF
open CategoryTheory Complexification
variable {C D : FilteredRationalCochainComplex.{u}}
/-- Scalar extension of an arbitrary actual rational chain map. No filtration
preservation, differential strictness, or finite-dimensionality is required. -/
def scalarChainMap (f : C.complex ⟶ D.complex) : C.complexifiedComplex ⟶ D.complexifiedComplex :=
  (scalarComplexIso C).hom ≫
    (scalarFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ (scalarComplexIso D).inv
@[simp] theorem scalarChainMap_f (f : C.complex ⟶ D.complex) (n : ℤ) :
    ((scalarChainMap f).f n).hom = (f.f n).hom.baseChange ℂ := rfl

theorem scalarCohomology_naturality (f : C.complex ⟶ D.complex) (n : ℤ) :
    HomologicalComplex.homologyMap (scalarChainMap f) n ≫
      ModuleCat.ofHom (scalarCohomologyEquiv D n).toLinearMap =
        ModuleCat.ofHom (scalarCohomologyEquiv C n).toLinearMap ≫
          scalarFunctor.map (HomologicalComplex.homologyMap f n) := by
  let Hn := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℂ) (ComplexShape.up ℤ) n
  change Hn.map (scalarChainMap f) ≫
    (Hn.map (scalarComplexIso D).hom ≫ (mappedCohomologyIso scalarFunctor D.complex n).hom) =
      Hn.map (scalarComplexIso C).hom ≫ (mappedCohomologyIso scalarFunctor C.complex n).hom ≫
        scalarFunctor.map (HomologicalComplex.homologyMap f n)
  simp only [scalarChainMap,CategoryTheory.Functor.map_comp,Category.assoc]
  have hc : Hn.map (scalarComplexIso D).inv ≫ Hn.map (scalarComplexIso D).hom ≫
      (mappedCohomologyIso scalarFunctor D.complex n).hom =
        (mappedCohomologyIso scalarFunctor D.complex n).hom :=
    (Hn.mapIso (scalarComplexIso D)).inv_hom_id_assoc _
  rw [hc]
  have hn := mappedCohomologyIso_naturality scalarFunctor f n
  change Hn.map ((scalarFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
    (mappedCohomologyIso scalarFunctor D.complex n).hom =
      (mappedCohomologyIso scalarFunctor C.complex n).hom ≫
        scalarFunctor.map (HomologicalComplex.homologyMap f n) at hn
  exact congrArg (fun t => Hn.map (scalarComplexIso C).hom ≫ t) hn

theorem scalarCohomology_naturality_linear (f : C.complex ⟶ D.complex) (n : ℤ) :
    (scalarCohomologyEquiv D n).toLinearMap.comp
      (HomologicalComplex.homologyMap (scalarChainMap f) n).hom =
        ((HomologicalComplex.homologyMap f n).hom.baseChange ℂ).comp
          (scalarCohomologyEquiv C n).toLinearMap :=
  congrArg ModuleCat.Hom.hom (scalarCohomology_naturality f n)

theorem scalarCohomology_naturality_apply (f : C.complex ⟶ D.complex) (n : ℤ)
    (x : C.complexifiedComplex.homology n) :
    scalarCohomologyEquiv D n (HomologicalComplex.homologyMap (scalarChainMap f) n x) =
      (HomologicalComplex.homologyMap f n).hom.baseChange ℂ (scalarCohomologyEquiv C n x) :=
  LinearMap.congr_fun (scalarCohomology_naturality_linear f n) x
@[simp] theorem scalarChainMap_id (C : FilteredRationalCochainComplex.{u}) :
    scalarChainMap (𝟙 C.complex) = 𝟙 C.complexifiedComplex := by
  simp [scalarChainMap]

@[simp] theorem scalarChainMap_comp {E : FilteredRationalCochainComplex.{u}}
    (f : C.complex ⟶ D.complex) (g : D.complex ⟶ E.complex) :
    scalarChainMap (f ≫ g) = scalarChainMap f ≫ scalarChainMap g := by
  simp [scalarChainMap,CategoryTheory.Functor.map_comp,Category.assoc]
end CodexAIGC.MixedHodge.ActualCohomScalarF