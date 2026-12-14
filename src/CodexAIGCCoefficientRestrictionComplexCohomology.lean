import CodexAIGCCoefficientRestrictionCohomology

/-! Prepared, unverified whole-complex restriction dictionary coherence.
The explicit sc' cycle/projection comparison agrees with canonical Hn. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientRestrictionCohomology
open CategoryTheory
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (C : CochainComplex (ModuleCat S) ℤ)

abbrev restrictedComplex := ((ModuleCat.restrictScalars f).mapHomologicalComplex
  (ComplexShape.up ℤ)).obj C

def computedCohomologyIso (n : ℤ) :
    (restrictedComplex f C).homology n ≅ (ModuleCat.restrictScalars f).obj (C.homology n) :=
  (restrictedComplex f C).homologyIsoSc' (n-1) n (n+1) (by simp) (by simp) ≪≫
    (C.sc' (n-1) n (n+1)).mapHomologyIso (ModuleCat.restrictScalars f) ≪≫
    (ModuleCat.restrictScalars f).mapIso (C.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).symm

theorem computedCohomologyIso_hom_eq (n : ℤ) :
    (computedCohomologyIso f C n).hom =
      (mappedCohomologyIso (ModuleCat.restrictScalars f) C n).hom := by
  let F := ModuleCat.restrictScalars f
  have hm : F.mapShortComplex.map (C.isoSc' (n-1) n (n+1) (by simp) (by simp)).hom =
      ((restrictedComplex f C).isoSc' (n-1) n (n+1) (by simp) (by simp)).hom := by
    have hgeneral (i j k : ℤ) (hi : (ComplexShape.up ℤ).prev j=i)
        (hk : (ComplexShape.up ℤ).next j=k) :
        F.mapShortComplex.map (C.isoSc' i j k hi hk).hom =
          ((restrictedComplex f C).isoSc' i j k hi hk).hom := by
      subst i
      subst k
      ext1
      · exact F.map_id _
      · exact F.map_id _
      · exact F.map_id _
    exact hgeneral (n-1) n (n+1) (by simp) (by simp)
  have hn := ShortComplex.mapHomologyIso_hom_naturality
    (C.isoSc' (n-1) n (n+1) (by simp) (by simp)).hom F
  rw [hm] at hn
  change ((restrictedComplex f C).homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom ≫
      ((C.sc' (n-1) n (n+1)).mapHomologyIso F).hom =
    (mappedCohomologyIso F C n).hom ≫ F.map
      (C.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom at hn
  have he := congrArg (fun g => g ≫ F.map
    (C.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv) hn
  simp only [Category.assoc,← Functor.map_comp,Iso.hom_inv_id] at he
  exact he

def cohomologyProjection (n : ℤ) :
    (C.sc' (n-1) n (n+1)).moduleCatLeftHomologyData.K ⟶ C.homology n :=
  (C.sc' (n-1) n (n+1)).moduleCatLeftHomologyData.π ≫
    (C.sc' (n-1) n (n+1)).moduleCatLeftHomologyData.homologyIso.inv ≫
    (C.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv

theorem cohomologyProjection_square (n : ℤ) :
    cohomologyProjection (restrictedComplex f C) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars f) C n).hom =
    ModuleCat.ofHom (shortCyclesEquiv f (C.sc' (n-1) n (n+1))).toLinearMap ≫
      (ModuleCat.restrictScalars f).map (cohomologyProjection C n) := by
  rw [← computedCohomologyIso_hom_eq f C n]
  change ((restrictedComplex f C).sc' (n-1) n (n+1)).moduleCatLeftHomologyData.π ≫
    ((restrictedComplex f C).sc' (n-1) n (n+1)).moduleCatLeftHomologyData.homologyIso.inv ≫
    ((restrictedComplex f C).homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv ≫
    (computedCohomologyIso f C n).hom = _
  simp only [computedCohomologyIso,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,
    Iso.inv_hom_id_assoc]
  have hp := congrArg (fun g => g ≫ (ModuleCat.restrictScalars f).map
    (C.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv)
    (shortCohomology_projection f (C.sc' (n-1) n (n+1)))
  simp only [cohomologyProjection,Functor.map_comp,Category.assoc] at hp ⊢
  exact hp
end CodexAIGC.MixedHodge.CoefficientRestrictionCohomology
