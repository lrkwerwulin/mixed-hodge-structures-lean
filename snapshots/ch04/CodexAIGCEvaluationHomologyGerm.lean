import CodexAIGCProperFiberOrdinary

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {T : TopCat} (V : Opens T) (y : T) (hy : y ∈ V)

/-- Taking germs of sections is a natural transformation from evaluation
on an open neighborhood to the stalk functor. -/
def evaluationGerm : evaluationSheafFunctor R T V ⟶
    CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y where
  app A := TopCat.Presheaf.germ A.obj V y hy
  naturality _ _ u := (TopCat.Presheaf.stalkFunctor_map_germ V y hy u.hom).symm

abbrev evaluationGermComplex (C : CochainComplex (ModuleSheaf R T) ℤ) :=
  (NatTrans.mapHomologicalComplex (evaluationGerm R V y hy) (.up ℤ)).app C

/-- The local comparison of section cohomology with sheaf cohomology
becomes the map on cohomology of the germ map after passing to the stalk. -/
theorem evaluationHomologyComparison_germ
    (C : CochainComplex (ModuleSheaf R T) ℤ) (n : ℤ) :
    evaluationHomologyComparison R T V C n ≫ TopCat.Presheaf.germ (C.homology n).obj V y hy =
      homologyMap (evaluationGermComplex R V y hy C) n ≫
        (mappedCohomologyIso (CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y) C n).hom := by
  let F := evaluationSheafFunctor R T V
  let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
  let τ := evaluationGerm R V y hy
  let K := (F.mapHomologicalComplex (.up ℤ)).obj C
  let L := (G.mapHomologicalComplex (.up ℤ)).obj C
  let g := evaluationGermComplex R V y hy C
  let eF := evaluationCyclesIso R T V C n
  let h := (C.sc n).leftHomologyData
  let eG : L.cycles n ≅ G.obj (C.cycles n) :=
    (h.map G).cyclesIso ≪≫ G.mapIso h.cyclesIso.symm
  let p := evaluationHomologyComparison R T V C n
  let q := (mappedCohomologyIso G C n).hom
  have hFi : eF.hom ≫ F.map (C.iCycles n) = K.iCycles n :=
    (Classical.choose_spec (exists_evaluationCyclesIso R T V C n)).1
  have hFp : K.homologyπ n ≫ p = eF.hom ≫ F.map (C.homologyπ n) :=
    (Classical.choose_spec (exists_evaluationHomologyComparison R T V C n)).1
  have hGi : eG.hom ≫ G.map (C.iCycles n) = L.iCycles n := by
    change ((h.map G).cyclesIso.hom ≫ G.map h.cyclesIso.inv) ≫ G.map (C.sc n).iCycles =
      ((C.sc n).map G).iCycles
    rw [Category.assoc, ← G.map_comp, h.cyclesIso_inv_comp_iCycles]
    exact (h.map G).cyclesIso_hom_comp_i
  have hGp : L.homologyπ n ≫ q = eG.hom ≫ G.map (C.homologyπ n) := by
    change ((C.sc n).map G).homologyπ ≫ ((C.sc n).mapHomologyIso G).hom = _
    rw [h.mapHomologyIso_eq G]
    simp only [eG, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [(h.map G).homologyπ_comp_homologyIso_hom_assoc, Category.assoc]
    change (h.map G).cyclesIso.hom ≫ G.map h.π ≫ G.map h.homologyIso.inv = _
    rw [← G.map_comp, h.π_comp_homologyIso_inv, G.map_comp]
    rfl
  have hc : cyclesMap g n ≫ eG.hom = eF.hom ≫ τ.app (C.cycles n) := by
    apply (cancel_mono (G.map (C.iCycles n))).mp
    rw [Category.assoc, hGi, cyclesMap_i, Category.assoc, ← τ.naturality,
      ← Category.assoc, hFi]
    rfl
  change p ≫ τ.app (C.homology n) = homologyMap g n ≫ q
  apply (cancel_epi (K.homologyπ n)).mp
  calc
    _ = eF.hom ≫ F.map (C.homologyπ n) ≫ τ.app (C.homology n) := by
      rw [← Category.assoc, hFp, Category.assoc]
    _ = eF.hom ≫ τ.app (C.cycles n) ≫ G.map (C.homologyπ n) := by
      rw [τ.naturality]
    _ = cyclesMap g n ≫ L.homologyπ n ≫ q := by
      rw [← Category.assoc, ← hc, Category.assoc, ← hGp]
    _ = _ := by rw [homologyπ_naturality_assoc]

#print axioms evaluationHomologyComparison_germ

end CodexAIGC.ProperBaseChange
