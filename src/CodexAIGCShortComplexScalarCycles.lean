import CodexAIGCNativeScalarExtensionTensor
import CodexAIGCCoefficientCounitNaturality

/-! Prepared and unverified: flat scalar extension on the actual module
cycles and quotient-projection of an arbitrary short complex. No finite
terms, filtration, Hodge structure, or compatibility square is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ShortComplexScalarCycles
open CategoryTheory Comparison
variable {R S : Type} [CommRing R] [CommRing S]
  (f : R →+* S) (hf : f.Flat) (T : ShortComplex (ModuleCat R))

def scalarCyclesIso :
    letI := extendScalars_preservesHomology f hf
    (ModuleCat.extendScalars f).obj T.moduleCatLeftHomologyData.K ≅
      (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.K := by
  letI := extendScalars_preservesHomology f hf
  exact (T.moduleCatLeftHomologyData.map (ModuleCat.extendScalars f)).cyclesIso.symm ≪≫
    (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.cyclesIso

def scalarQuotientHomologyIso :
    letI := extendScalars_preservesHomology f hf
    (ModuleCat.extendScalars f).obj T.moduleCatLeftHomologyData.H ≅
      (T.map (ModuleCat.extendScalars f)).homology := by
  letI := extendScalars_preservesHomology f hf
  exact (T.moduleCatLeftHomologyData.map (ModuleCat.extendScalars f)).homologyIso.symm

theorem scalarCyclesIso_embedding :
    letI := extendScalars_preservesHomology f hf
    (scalarCyclesIso f hf T).hom ≫
      (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.i =
    (ModuleCat.extendScalars f).map T.moduleCatLeftHomologyData.i := by
  letI := extendScalars_preservesHomology f hf
  change (T.moduleCatLeftHomologyData.map (ModuleCat.extendScalars f)).cyclesIso.inv ≫
    (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.cyclesIso.hom ≫
      (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.i = _
  rw [ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]
  rfl

theorem scalarQuotientHomologyIso_projection :
    letI := extendScalars_preservesHomology f hf
    (ModuleCat.extendScalars f).map T.moduleCatLeftHomologyData.π ≫
      (scalarQuotientHomologyIso f hf T).hom =
    (scalarCyclesIso f hf T).hom ≫
      (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.π ≫
        (T.map (ModuleCat.extendScalars f)).moduleCatHomologyIso.inv := by
  letI := extendScalars_preservesHomology f hf
  change (T.moduleCatLeftHomologyData.map (ModuleCat.extendScalars f)).π ≫
    (T.moduleCatLeftHomologyData.map (ModuleCat.extendScalars f)).homologyIso.inv =
    (T.moduleCatLeftHomologyData.map (ModuleCat.extendScalars f)).cyclesIso.inv ≫
      (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.cyclesIso.hom ≫
        (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.π ≫
          (T.map (ModuleCat.extendScalars f)).moduleCatHomologyIso.inv
  change _ = (T.moduleCatLeftHomologyData.map (ModuleCat.extendScalars f)).cyclesIso.inv ≫
    (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.cyclesIso.hom ≫
    (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.π ≫
    (T.map (ModuleCat.extendScalars f)).moduleCatLeftHomologyData.homologyIso.inv
  rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
  rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
  simp only [Iso.hom_inv_id_assoc]


theorem scalarQuotientHomologyIso_asCanonical :
    letI := extendScalars_preservesHomology f hf
    (scalarQuotientHomologyIso f hf T).hom =
      (ModuleCat.extendScalars f).map T.moduleCatHomologyIso.inv ≫
        (T.mapHomologyIso (ModuleCat.extendScalars f)).inv := by
  letI := extendScalars_preservesHomology f hf
  let h := T.moduleCatLeftHomologyData
  have hm : (T.mapHomologyIso (ModuleCat.extendScalars f)).inv =
      (ModuleCat.extendScalars f).map h.homologyIso.hom ≫
        (h.map (ModuleCat.extendScalars f)).homologyIso.inv := by
    rw [h.mapHomologyIso_eq (ModuleCat.extendScalars f)]
    rfl
  rw [hm]
  change (h.map (ModuleCat.extendScalars f)).homologyIso.inv =
    (ModuleCat.extendScalars f).map h.homologyIso.inv ≫
      (ModuleCat.extendScalars f).map h.homologyIso.hom ≫
        (h.map (ModuleCat.extendScalars f)).homologyIso.inv
  change (h.map (ModuleCat.extendScalars f)).homologyIso.inv =
    ((ModuleCat.extendScalars f).mapIso h.homologyIso).inv ≫
      ((ModuleCat.extendScalars f).mapIso h.homologyIso).hom ≫ _
  simp only [Iso.inv_hom_id_assoc]
end CodexAIGC.MixedHodge.ShortComplexScalarCycles