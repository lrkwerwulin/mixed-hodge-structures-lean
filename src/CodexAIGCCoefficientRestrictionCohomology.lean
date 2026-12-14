import CodexAIGCBoundedCoefficientComparisons
import CodexAIGCComplexCohomologyFunctor

/-! Prepared, unverified scalar-restriction cohomology dictionary on actual
cycle/projection classes; the compatibility square is derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientRestrictionCohomology
open CategoryTheory
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (T : ShortComplex (ModuleCat S))

def shortCyclesEquiv :
    (T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.K ≃ₗ[K]
      (ModuleCat.restrictScalars f).obj T.moduleCatLeftHomologyData.K :=
  (((T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.cyclesIso.symm) ≪≫
    (T.moduleCatLeftHomologyData.map (ModuleCat.restrictScalars f)).cyclesIso).toLinearEquiv

theorem shortCyclesEquiv_embedding :
    ModuleCat.ofHom (shortCyclesEquiv f T).toLinearMap ≫
      (ModuleCat.restrictScalars f).map T.moduleCatLeftHomologyData.i =
    (T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.i := by
  change (T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.cyclesIso.inv ≫
    (T.moduleCatLeftHomologyData.map (ModuleCat.restrictScalars f)).cyclesIso.hom ≫
    (T.moduleCatLeftHomologyData.map (ModuleCat.restrictScalars f)).i = _
  rw [ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]

theorem shortCyclesEquiv_value
    (x : (T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.K) :
    (shortCyclesEquiv f T x).val=x.val :=
  congrArg (fun g => g.hom x) (shortCyclesEquiv_embedding f T)

theorem shortCohomology_projection :
    (T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.π ≫
      (T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.homologyIso.inv ≫
      (T.mapHomologyIso (ModuleCat.restrictScalars f)).hom =
    ModuleCat.ofHom (shortCyclesEquiv f T).toLinearMap ≫
      (ModuleCat.restrictScalars f).map
        (T.moduleCatLeftHomologyData.π ≫ T.moduleCatLeftHomologyData.homologyIso.inv) := by
  rw [T.moduleCatLeftHomologyData.mapHomologyIso_eq (ModuleCat.restrictScalars f)]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Functor.map_comp]
  rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv_assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  rfl
end CodexAIGC.MixedHodge.CoefficientRestrictionCohomology
