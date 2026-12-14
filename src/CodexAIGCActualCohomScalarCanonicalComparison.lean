import CodexAIGCActualCohomScalarFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.ActualCohomScalarF
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})
theorem computedScalarCohomologyEquiv_eq (n : ℤ) :
    computedScalarCohomologyEquiv C n = scalarCohomologyEquiv C n := by
  have hid : (scalarComplexIso C).hom = 𝟙 C.complexifiedComplex := rfl
  have hmap : scalarFunctor.mapShortComplex.map
      (C.complex.isoSc' (n-1) n (n+1) (by simp) (by simp)).hom =
        (C.complexifiedComplex.isoSc' (n-1) n (n+1) (by simp) (by simp)).hom := by
    have hgeneral (i j k : ℤ) (hi : (ComplexShape.up ℤ).prev j=i)
        (hk : (ComplexShape.up ℤ).next j=k) :
        scalarFunctor.mapShortComplex.map (C.complex.isoSc' i j k hi hk).hom =
          (C.complexifiedComplex.isoSc' i j k hi hk).hom := by
      subst i; subst k
      ext1
      · change scalarFunctor.map (𝟙 (C.complex.X ((ComplexShape.up ℤ).prev j))) = 𝟙 _
        exact scalarFunctor.map_id _
      · change scalarFunctor.map (𝟙 (C.complex.X j)) = 𝟙 _
        exact scalarFunctor.map_id _
      · change scalarFunctor.map (𝟙 (C.complex.X ((ComplexShape.up ℤ).next j))) = 𝟙 _
        exact scalarFunctor.map_id _
    exact hgeneral (n-1) n (n+1) (by simp) (by simp)
  have hn := ShortComplex.mapHomologyIso_hom_naturality
    (C.complex.isoSc' (n-1) n (n+1) (by simp) (by simp)).hom scalarFunctor
  rw [hmap] at hn
  change (C.complexifiedComplex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom ≫
    ((C.complex.sc' (n-1) n (n+1)).mapHomologyIso scalarFunctor).hom =
      ((C.complex.sc n).mapHomologyIso scalarFunctor).hom ≫
        scalarFunctor.map (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom at hn
  have he := congrArg (fun f => f ≫ scalarFunctor.map
    (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv) hn
  simp only [Category.assoc,← Functor.map_comp,Iso.hom_inv_id] at he
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at he
  have hcat : ModuleCat.ofHom (computedScalarCohomologyEquiv C n).toLinearMap =
      ModuleCat.ofHom (scalarCohomologyEquiv C n).toLinearMap := by
    change (C.complexifiedComplex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom ≫
      ((C.complex.sc' (n-1) n (n+1)).mapHomologyIso scalarFunctor).hom ≫
        scalarFunctor.map (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv =
      HomologicalComplex.homologyMap (scalarComplexIso C).hom n ≫
        ((C.complex.sc n).mapHomologyIso scalarFunctor).hom
    rw [hid,HomologicalComplex.homologyMap_id,Category.id_comp]
    exact he

  apply LinearEquiv.toLinearMap_injective
  exact congrArg ModuleCat.Hom.hom hcat

theorem scalarCohomology_projection (n : ℤ) :
    (scalarCohomologyEquiv C n).toLinearMap.comp
      (C.toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n) =
        ((C.cohomologyProjection n).baseChange ℂ).comp (C.cyclesComplexEquiv n).symm.toLinearMap := by
  rw [← computedScalarCohomologyEquiv_eq]
  exact computedScalarCohomology_projection C n

theorem scalarCohomology_projection_apply (n : ℤ)
    (x : C.toComplexBifiltered.toWeightedCochainComplex.cochainCycles n) :
    scalarCohomologyEquiv C n (C.toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n x) =
      (C.cohomologyProjection n).baseChange ℂ ((C.cyclesComplexEquiv n).symm x) :=
  LinearMap.congr_fun (scalarCohomology_projection C n) x
theorem scalarCohomology_hodge_step (n p : ℤ) :
    ((C.toComplexBifiltered.cohomologyFiltration n).step p).map
      (scalarCohomologyEquiv C n).toLinearMap = (C.cohomologyHodge n).step p := by
  rw [← computedScalarCohomologyEquiv_eq]
  exact computedScalarCohomology_hodge_step C n p
end CodexAIGC.MixedHodge.ActualCohomScalarF