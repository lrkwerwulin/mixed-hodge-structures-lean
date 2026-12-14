import CodexAIGCActualCohomScalarProjection
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.ActualCohomScalarF
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})
theorem computedScalarCohomology_projection (n : ℤ) :
    (computedScalarCohomologyEquiv C n).toLinearMap.comp
      (C.toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n) =
        ((C.cohomologyProjection n).baseChange ℂ).comp (C.cyclesComplexEquiv n).symm.toLinearMap := by
  have hcat : ModuleCat.ofHom ((computedScalarCohomologyEquiv C n).toLinearMap.comp
      (C.toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n)) =
    ModuleCat.ofHom (((C.cohomologyProjection n).baseChange ℂ).comp
      (C.cyclesComplexEquiv n).symm.toLinearMap) := by
    change ModuleCat.ofHom (C.toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n) ≫
      ModuleCat.ofHom (computedScalarCohomologyEquiv C n).toLinearMap =
        ModuleCat.ofHom (C.cyclesComplexEquiv n).symm.toLinearMap ≫
          scalarFunctor.map (ModuleCat.ofHom (C.cohomologyProjection n))
    change (C.complexifiedComplex.sc' (n-1) n (n+1)).moduleCatLeftHomologyData.π ≫
      (C.complexifiedComplex.sc' (n-1) n (n+1)).moduleCatLeftHomologyData.homologyIso.inv ≫
      (C.complexifiedComplex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv ≫
      ((C.complexifiedComplex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom ≫
        ((C.complex.sc' (n-1) n (n+1)).mapHomologyIso scalarFunctor).hom ≫
          scalarFunctor.map (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv) =
        ModuleCat.ofHom (C.cyclesComplexEquiv n).symm.toLinearMap ≫ scalarFunctor.map
          ((C.complex.sc' (n-1) n (n+1)).moduleCatLeftHomologyData.π ≫
            (C.complex.sc' (n-1) n (n+1)).moduleCatLeftHomologyData.homologyIso.inv ≫
              (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv)
    simp only [Iso.inv_hom_id_assoc,Functor.map_comp]
    rw [← shortCyclesEquiv_eq C n]
    have hp := congrArg (fun f => f ≫ scalarFunctor.map
        (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv)
        (shortCohomology_projection (C.complex.sc' (n-1) n (n+1)))
    simp only [Functor.map_comp,Category.assoc] at hp
    exact hp

  exact congrArg ModuleCat.Hom.hom hcat

theorem computedScalarCohomology_hodge_step (n p : ℤ) :
    ((C.toComplexBifiltered.cohomologyFiltration n).step p).map
      (computedScalarCohomologyEquiv C n).toLinearMap = (C.cohomologyHodge n).step p := by
  change ((((C.hodge n).step p).comap
    (C.toComplexBifiltered.toWeightedCochainComplex.cochainCycles n).subtype).map
      (C.toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n)).map
        (computedScalarCohomologyEquiv C n).toLinearMap =
    (((C.hodge n).step p).comap ((C.cochainCycles n).subtype.baseChange ℂ)).map
      ((C.cohomologyProjection n).baseChange ℂ)
  rw [← Submodule.map_comp,computedScalarCohomology_projection,Submodule.map_comp,
    C.cyclesComplexEquiv_subspace]
end CodexAIGC.MixedHodge.ActualCohomScalarF