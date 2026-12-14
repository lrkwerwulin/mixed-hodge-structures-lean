import CodexAIGCEvaluationHomologyGerm

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

/-- The canonical cohomology comparison sends a germ from an open
neighborhood to the cohomology of the degreewise germ of its resolution. -/
theorem localDirectImageGerm_comp_canonicalComparison
    (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (y : T) (V : Opens T) (hy : y ∈ V) (n : ℤ) :
    (localDirectImageCohomologyUnit R f n).app (op V) ≫
      TopCat.Presheaf.germ (localDirectImageCohomologySheaf R f n).obj V y hy ≫
      (CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y).map
        (canonicalDirectImageCohomologyIso R f n).hom =
      (localDirectImageInjectiveIso R f V n).hom ≫
        homologyMap (evaluationGermComplex R V y hy
          (derivedDirectImagePlus R f (constantPlus R S)).obj) n ≫
        (mappedCohomologyIso (CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y)
          (derivedDirectImagePlus R f (constantPlus R S)).obj n).hom := by
  let J := Opens.grothendieckTopology T
  let B := localDirectImageCohomologyPresheaf R f n
  let C := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let A := C.homology n
  let adj := sheafificationAdjunction J (ModuleCat R)
  let Φ := canonicalDirectImageCohomologyMap R f n
  let φ := canonicalDirectImageCohomologyPresheafMap R f n
  have hφ : adj.unit.app B ≫ Φ.hom = φ := by
    have hu := adj.homEquiv_unit B A Φ
    have he : (adj.homEquiv B A) Φ = φ := (adj.homEquiv B A).apply_symm_apply φ
    exact hu.symm.trans he
  have hφV : (localDirectImageCohomologyUnit R f n).app (op V) ≫ Φ.hom.app (op V) =
      (localDirectImageInjectiveIso R f V n).hom ≫
        evaluationHomologyComparison R T V C n :=
    NatTrans.congr_app hφ (op V)
  have hG : TopCat.Presheaf.germ (localDirectImageCohomologySheaf R f n).obj V y hy ≫
      (CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y).map Φ =
        Φ.hom.app (op V) ≫ TopCat.Presheaf.germ A.obj V y hy :=
    TopCat.Presheaf.stalkFunctor_map_germ V y hy Φ.hom
  change (localDirectImageCohomologyUnit R f n).app (op V) ≫
    TopCat.Presheaf.germ (localDirectImageCohomologySheaf R f n).obj V y hy ≫
    (CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y).map Φ = _
  rw [hG, ← Category.assoc, hφV, Category.assoc, evaluationHomologyComparison_germ]

#print axioms localDirectImageGerm_comp_canonicalComparison

end CodexAIGC.ProperBaseChange
