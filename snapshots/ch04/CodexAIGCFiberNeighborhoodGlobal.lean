import CodexAIGCFiberNeighborhoodRestriction
import CodexAIGCPetersSteenbrinkCh04CanonicalDirectImage

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafCoefficients
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable {X : TopCat} (R : Type) [CommRing R] (K : Set X) (U : OpenNeighborhood K)

/-- Comparing global sections of the restricted complex with the original
neighborhood sections gives the previously normalized fiber restriction. -/
theorem neighborhoodRestrictionGlobal_f (C : CochainComplex (ModuleSheaf R X) ℤ) (i : ℤ) :
    letI := nativeGlobalSectionsZeroCh04 R (TopCat.of U.val)
    (((nativeGlobalSections R (TopCat.of U.val)).mapHomologicalComplex (.up ℤ)).map
        (neighborhoodRestrictionComplex R K U C) ≫
      (globalPushforwardComplexIso R (toNeighborhood K U)
        (inverseImageComplex R (subsetInclusion K) C)).hom).f i ≫
        (globalSectionsWholeIso (TopCat.of K) R).hom.app (restriction (C.X i) K) =
      (openGlobalComplexIso R U.val C).hom.f i ≫
        restrictNeighborhoodSection (C.X i) K U := by
  let O := U.val
  let S := TopCat.of O
  let T := TopCat.of K
  let A := C.X i
  let B := restriction A K
  let C₀ := (TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A
  let p := toNeighborhood K U
  let g := neighborhoodRestrictionMap R K U A
  let G := nativeGlobalSections R S
  let eS := globalSectionsWholeIso S R
  let eT := globalSectionsWholeIso T R
  have hn : G.map g ≫ eS.hom.app ((TopCat.Sheaf.pushforward (ModuleCat R) p).obj B) =
      eS.hom.app C₀ ≫ g.hom.app (op (⊤ : Opens S)) := eS.hom.naturality g
  change (G.map g ≫ (globalPushforwardIso R p B).hom) ≫ eT.hom.app B =
    (OpenSectionsComparison.iso R O).hom.app A ≫ restrictNeighborhoodSection A K U
  calc
    _ = G.map g ≫ eS.hom.app ((TopCat.Sheaf.pushforward (ModuleCat R) p).obj B) := by
      change (G.map g ≫ (eS.hom.app _ ≫ eT.inv.app B)) ≫ eT.hom.app B = _
      simp only [Category.assoc, Iso.inv_hom_id_app]
      exact congrArg (fun t => G.map g ≫ t)
        (Category.comp_id (eS.hom.app ((TopCat.Sheaf.pushforward (ModuleCat R) p).obj B)))
    _ = eS.hom.app C₀ ≫ g.hom.app (op (⊤ : Opens S)) := hn
    _ = _ := by
      rw [OpenSectionsComparison.iso_hom_app, ← neighborhoodRestrictionMap_sections R K U A]
      let u := OpenSectionsComparison.unit R O A
      letI : IsIso u := OpenSectionsComparison.unit_isIso R O A
      change eS.hom.app C₀ ≫ g.hom.app (op ⊤) =
        (eS.hom.app C₀ ≫ inv u) ≫ (u ≫ g.hom.app (op ⊤))
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]

#print axioms neighborhoodRestrictionGlobal_f

end CodexAIGC.ProperBaseChange
