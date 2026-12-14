import CodexAIGCActualCohomScalarF
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.ActualCohomScalarF
open CategoryTheory Complexification
variable (S : ShortComplex (ModuleCat.{u} ℚ))
def shortCyclesEquiv : (S.map scalarFunctor).moduleCatLeftHomologyData.K ≃ₗ[ℂ]
    scalarFunctor.obj S.moduleCatLeftHomologyData.K :=
  (((S.map scalarFunctor).moduleCatLeftHomologyData.cyclesIso.symm) ≪≫
    (S.moduleCatLeftHomologyData.map scalarFunctor).cyclesIso).toLinearEquiv

theorem shortCyclesEquiv_embedding :
    ModuleCat.ofHom (shortCyclesEquiv S).toLinearMap ≫ scalarFunctor.map S.moduleCatLeftHomologyData.i =
      (S.map scalarFunctor).moduleCatLeftHomologyData.i := by
  change (S.map scalarFunctor).moduleCatLeftHomologyData.cyclesIso.inv ≫
    (S.moduleCatLeftHomologyData.map scalarFunctor).cyclesIso.hom ≫
      (S.moduleCatLeftHomologyData.map scalarFunctor).i = _
  rw [ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]

theorem shortCohomology_projection :
    (S.map scalarFunctor).moduleCatLeftHomologyData.π ≫
      (S.map scalarFunctor).moduleCatLeftHomologyData.homologyIso.inv ≫
        (S.mapHomologyIso scalarFunctor).hom =
      ModuleCat.ofHom (shortCyclesEquiv S).toLinearMap ≫
        scalarFunctor.map (S.moduleCatLeftHomologyData.π ≫ S.moduleCatLeftHomologyData.homologyIso.inv) := by
  rw [S.moduleCatLeftHomologyData.mapHomologyIso_eq scalarFunctor]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Functor.map_comp]
  rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv_assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  rfl
end CodexAIGC.MixedHodge.ActualCohomScalarF