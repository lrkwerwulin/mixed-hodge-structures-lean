import CodexAIGCStacksReesSheafBlowup
import CodexAIGCStacksIdealSheafComap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Graded Opposite

universe u

namespace CodexAIGC.Stacks.Blowup

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- An affine chart of the source gives an affine open of the target. -/
def affineImage (U : X.affineOpens) : Y.affineOpens :=
  ⟨f ''ᵁ U.1, U.2.image_of_isOpenImmersion f⟩

theorem affineImage_mono {U V : X.affineOpens} (h : U ≤ V) :
    affineImage f U ≤ affineImage f V :=
  f.image_mono h

theorem ideal_map_affineImage_eq (I : Y.IdealSheafData) (U : X.affineOpens) :
    (I.ideal (affineImage f U)).map (f.appIso U.1).hom.hom = (I.comap f).ideal U := by
  simpa only [affineImage, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    using CodexAIGC.Stacks.IdealSheaf.ideal_map_hom_eq_comap_inv
      (f.appIso U.1) (I.ideal (affineImage f U))

/-- The section-ring isomorphisms on the images of affine opens respect restriction. -/
theorem affineImage_appIso_naturality {U V : X.affineOpens} (h : U ≤ V) :
    sheafRestrict (affineImage_mono f h) ≫ (f.appIso U.1).hom =
      (f.appIso V.1).hom ≫ sheafRestrict h := by
  have hi : sheafRestrict h ≫ (f.appIso U.1).inv =
      (f.appIso V.1).inv ≫ sheafRestrict (affineImage_mono f h) := by
    have k := f.appIso_inv_naturality (homOfLE h).op
    rw [Functor.op_map] at k
    change _ = (f.appIso V.1).inv ≫
      Y.presheaf.map ((f.opensFunctor).map (homOfLE h)).op at k
    rw [Scheme.Hom.opensFunctor_map_homOfLE] at k
    exact k
  apply (cancel_mono (f.appIso U.1).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, hi,
    Iso.hom_inv_id_assoc]

/-- The graded map of Rees algebras on a chart and its image under the open immersion. -/
def reesOpenComparison (I : Y.IdealSheafData) (U : X.affineOpens) :
    reesGrading (I.ideal (affineImage f U)) →+*ᵍ reesGrading ((I.comap f).ideal U) :=
  reesGradedMap (f.appIso U.1).hom.hom (I.ideal (affineImage f U))
    ((I.comap f).ideal U) (ideal_map_affineImage_eq f I U)

/-- Changing the base by an open immersion commutes with restriction of Rees charts. -/
theorem reesOpenComparison_naturality (I : Y.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V) :
    (reesRestrict (I.comap f) h).comp (reesOpenComparison f I V) =
      (reesOpenComparison f I U).comp (reesRestrict I (affineImage_mono f h)) := by
  refine GradedRingHom.ext fun p ↦ Subtype.ext ?_
  change Polynomial.map (sheafRestrict h).hom
      (Polynomial.map (f.appIso V.1).hom.hom p.val) =
    Polynomial.map (f.appIso U.1).hom.hom
      (Polynomial.map (sheafRestrict (affineImage_mono f h)).hom p.val)
  rw [Polynomial.map_map, Polynomial.map_map, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, affineImage_appIso_naturality]

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.ideal_map_affineImage_eq
#print axioms CodexAIGC.Stacks.Blowup.affineImage_appIso_naturality
#print axioms CodexAIGC.Stacks.Blowup.reesOpenComparison_naturality
