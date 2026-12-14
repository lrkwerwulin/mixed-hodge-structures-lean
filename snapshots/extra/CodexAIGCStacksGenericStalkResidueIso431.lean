import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ResidueField

/-!
SPDX-License-Identifier: Apache-2.0
Unfrozen source-only actual scheme/model residue comparison draft.
The original objects, actual residue maps, stalks, generic points and scalar squares are retained.
This supplies genuine scheme-side leaves; it does not assume or prove the remaining0552
common nonempty-open isomorphism, and adds no finite-presentation or separatedness premise.
No SourcePlan/Prepared, independent acceptance or native result is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace
universe u
namespace AlgebraicGeometry

noncomputable def genericStalkResidueFieldIso (Z : Scheme.{u}) [IsIntegral Z] :
    Z.presheaf.stalk (genericPoint Z) ≅ Z.residueField (genericPoint Z) := by
  refine (RingEquiv.ofBijective (Z.residue (genericPoint Z)).hom ?_).toCommRingCatIso
  constructor
  · change Function.Injective (IsLocalRing.residue (Z.presheaf.stalk _))
    rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue,
      IsLocalRing.maximalIdeal_eq_bot]
  · exact Z.residue_surjective _

/-- The isomorphism `genericStalkResidueFieldIso Z` is the residue map at the generic point. -/

theorem genericStalkResidueFieldIso_hom (Z : Scheme.{u}) [IsIntegral Z] :
    (genericStalkResidueFieldIso Z).hom = Z.residue (genericPoint Z) := rfl

/-- Transporting a morphism out of the residue field at `a` along `h : a = b` is precomposition
with the identification of the residue fields at `b` and at `a` induced by `h`. -/

theorem cast_residueField_hom {S : Scheme.{u}} {a b : S} (h : a = b)
    {T : CommRingCat} (f : S.residueField a ⟶ T) :
    h ▸ f = eqToHom (congrArg (fun z => S.residueField z) h.symm) ≫ f := by
  cases h
  simp

/-- The specialization map between the stalks at equal points is the identification of the
stalks induced by the equality. -/

private theorem residue_comp_eqToHom {S : Scheme.{u}} {a b : S} (h : b = a) {T : CommRingCat}
    (f : S.residueField a ⟶ T) :
    S.residue b ≫ eqToHom (congrArg (fun z => S.residueField z) h) ≫ f =
      eqToHom (congrArg (fun z => S.presheaf.stalk z) h) ≫ S.residue a ≫ f := by
  cases h
  simp

/-- Let `e` be an isomorphism of the residue fields at the generic points of integral schemes over
`S`, compatible with the maps from the residue field of `S` at the common image. Then the inverse
of the induced isomorphism of the local rings at the generic points is compatible with the stalk
maps from `S`. -/

private theorem transport_comp_hom_of_comp_inv {α : Type u}
    (F : α → CommRingCat.{u}) {a b : α} (h : a = b) {M N : CommRingCat.{u}}
    (u : F a ⟶ M) (e : M ≅ N) (v : F b ⟶ N)
    (H : v ≫ e.inv = eqToHom (congrArg F h.symm) ≫ u) :
    h ▸ (u ≫ e.hom) = v := by
  cases h
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_refl,
    Category.id_comp] using (congrArg (fun k => k ≫ e.hom) H).symm

theorem genericStalkMap_commutes_of_residueFieldIso
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsIntegral X] [IsIntegral Y]
    (h : sX (genericPoint X) = sY (genericPoint Y))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (he : h ▸ (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y)) :
    sY.stalkMap (genericPoint Y) ≫
        (genericStalkResidueFieldIso X ≪≫ e ≪≫ (genericStalkResidueFieldIso Y).symm).inv =
      eqToHom (congrArg (fun z => S.presheaf.stalk z) h.symm) ≫
        sX.stalkMap (genericPoint X) := by
  apply (cancel_mono (genericStalkResidueFieldIso X).hom).1
  simp only [Iso.trans_inv, Category.assoc]
  simp only [Iso.symm_inv, Iso.inv_hom_id]
  simp only [Category.comp_id, genericStalkResidueFieldIso_hom]
  rw [← Scheme.residue_residueFieldMap_assoc sY (genericPoint Y) e.inv,
    ← Scheme.residue_residueFieldMap sX (genericPoint X)]
  have he' : eqToHom (congrArg (fun z => S.residueField z) h.symm) ≫
      (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y) := by
    simpa [cast_residueField_hom] using he
  calc
    _ = S.residue (sY (genericPoint Y)) ≫
          (eqToHom (congrArg (fun z => S.residueField z) h.symm) ≫
            (sX.residueFieldMap (genericPoint X) ≫ e.hom)) ≫ e.inv := by rw [← he']
    _ = eqToHom (congrArg (fun z => S.presheaf.stalk z) h.symm) ≫
          S.residue (sX (genericPoint X)) ≫ sX.residueFieldMap (genericPoint X) := by
      simp only [Category.assoc]
      rw [residue_comp_eqToHom h.symm]
      simp


theorem exists_genericStalkIso_of_residueFieldIso
    {S X Y : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsIntegral X] [IsIntegral Y]
    (h : sX (genericPoint X) = sY (genericPoint Y))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (he : h ▸ (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y)) :
    ∃ e' : X.presheaf.stalk (genericPoint X) ≅ Y.presheaf.stalk (genericPoint Y),
      h ▸ (sX.stalkMap (genericPoint X) ≫ e'.hom) = sY.stalkMap (genericPoint Y) :=
  ⟨genericStalkResidueFieldIso X ≪≫ e ≪≫ (genericStalkResidueFieldIso Y).symm,
    transport_comp_hom_of_comp_inv (fun z ↦ S.presheaf.stalk z) h
      (sX.stalkMap (genericPoint X)) _ (sY.stalkMap (genericPoint Y))
      (genericStalkMap_commutes_of_residueFieldIso sX sY h e he)⟩


end AlgebraicGeometry
end

#print axioms AlgebraicGeometry.genericStalkResidueFieldIso
#print axioms AlgebraicGeometry.genericStalkResidueFieldIso_hom
#print axioms AlgebraicGeometry.cast_residueField_hom
#print axioms AlgebraicGeometry.genericStalkMap_commutes_of_residueFieldIso
#print axioms AlgebraicGeometry.exists_genericStalkIso_of_residueFieldIso
