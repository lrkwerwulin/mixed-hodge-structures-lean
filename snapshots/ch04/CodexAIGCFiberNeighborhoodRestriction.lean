import CodexAIGCConstantDirectImageMate
import CodexAIGCOpenSectionsComparison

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

/-- The inclusion of the subset factors through every open neighborhood. -/
def toNeighborhood : TopCat.of K ⟶ TopCat.of U.val :=
  TopCat.ofHom ⟨fun z => ⟨z.val, U.property z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem toNeighborhood_comp : toNeighborhood K U ≫ U.val.inclusion' = subsetInclusion K := rfl

/-- Restriction on the neighborhood, obtained by transposing the ambient
restriction unit along the open inclusion. -/
def neighborhoodRestrictionMap (A : ModuleSheaf R X) :
    (TopCat.Sheaf.pullback (ModuleCat R) U.val.inclusion').obj A ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) (toNeighborhood K U)).obj (restriction A K) :=
  ((sheafAdjunction R U.val.inclusion').homEquiv A _).symm
    ((sheafAdjunction R (subsetInclusion K)).unit.app A)

theorem neighborhoodRestrictionMap_unit (A : ModuleSheaf R X) :
    (sheafAdjunction R U.val.inclusion').unit.app A ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) U.val.inclusion').map
        (neighborhoodRestrictionMap R K U A) =
      (sheafAdjunction R (subsetInclusion K)).unit.app A := by
  let e := sheafAdjunction R U.val.inclusion'
  exact (e.homEquiv_unit A _ _).symm.trans ((e.homEquiv A _).apply_symm_apply _)

theorem neighborhoodRestrictionMap_naturality {A B : ModuleSheaf R X} (u : A ⟶ B) :
    (TopCat.Sheaf.pullback (ModuleCat R) U.val.inclusion').map u ≫
        neighborhoodRestrictionMap R K U B =
      neighborhoodRestrictionMap R K U A ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (toNeighborhood K U)).map
          ((TopCat.Sheaf.pullback (ModuleCat R) (subsetInclusion K)).map u) := by
  let e := sheafAdjunction R U.val.inclusion'
  apply (e.homEquiv _ _).injective
  rw [e.homEquiv_naturality_left, e.homEquiv_naturality_right]
  dsimp only [neighborhoodRestrictionMap]
  change u ≫ ((e.homEquiv B _) ((e.homEquiv B _).symm _)) =
    ((e.homEquiv A _) ((e.homEquiv A _).symm _)) ≫ _
  simp only [Equiv.apply_symm_apply]
  exact (sheafAdjunction R (subsetInclusion K)).unit.naturality u

/-- On neighborhood sections the restriction obtained from adjunction is
the same as the normalized degree-zero restriction. -/
theorem neighborhoodRestrictionMap_sections (A : ModuleSheaf R X) :
    OpenSectionsComparison.unit R U.val A ≫
        (neighborhoodRestrictionMap R K U A).hom.app (op ⊤) =
      restrictNeighborhoodSection A K U := by
  let e := U.val.inclusion'
  let p := toNeighborhood K U
  let q := subsetInclusion K
  let B := restriction A K
  let g := neighborhoodRestrictionMap R K U A
  let η := (sheafAdjunction R e).unit.app A
  let θ := (sheafAdjunction R q).unit.app A
  let V := (Opens.map e).obj U.val
  let W := (Opens.map q).obj U.val
  have hV : V = ⊤ := Opens.inclusion'_map_eq_top U.val
  have hW : W = ⊤ := eq_top_iff.mpr fun x _ => U.property x.property
  have hg : η.hom.app (op U.val) ≫ g.hom.app (op V) = θ.hom.app (op U.val) :=
    NatTrans.congr_app (congrArg (fun t => t.hom) (neighborhoodRestrictionMap_unit R K U A))
      (op U.val)
  have ht := eqToHom_naturality (fun V' : Opens (TopCat.of U.val) => g.hom.app (op V')) hV
  have ht' :
      g.hom.app (op V) ≫ eqToHom (congrArg (fun W' : Opens (TopCat.of K) =>
        B.obj.obj (op W')) hW) =
      eqToHom (congrArg (fun V' : Opens (TopCat.of U.val) =>
        ((TopCat.Sheaf.pullback (ModuleCat R) e).obj A).obj.obj (op V')) hV) ≫
        g.hom.app (op ⊤) := ht
  have hr : B.obj.map (homOfLE (show (⊤ : Opens (TopCat.of K)) ≤ W from hW.ge)).op =
      eqToHom (congrArg (fun W' : Opens (TopCat.of K) => B.obj.obj (op W')) hW) := by
    let r : (⊤ : Opens (TopCat.of K)) ⟶ W := homOfLE hW.ge
    have he : r = eqToHom hW.symm := Subsingleton.elim _ _
    change B.obj.map r.op = _
    rw [he, eqToHom_op, eqToHom_map]
  change (η.hom.app (op U.val) ≫ _) ≫ g.hom.app (op ⊤) =
    θ.hom.app (op U.val) ≫ B.obj.map (homOfLE (show (⊤ : Opens (TopCat.of K)) ≤ W from hW.ge)).op
  rw [Category.assoc, ← ht', ← Category.assoc, hg, hr]

/-- The same restriction applied term by term to a sheaf complex. -/
def neighborhoodRestrictionComplex (C : CochainComplex (ModuleSheaf R X) ℤ) :
    inverseImageComplex R U.val.inclusion' C ⟶
      directImageComplex R (toNeighborhood K U) (inverseImageComplex R (subsetInclusion K) C) :=
  CochainComplex.ofHom (fun i => neighborhoodRestrictionMap R K U (C.X i))
    (by
      intro i
      simpa only [inverseImageComplex, directImageComplex, CochainComplex.of_d] using
        (neighborhoodRestrictionMap_naturality R K U (C.d i (i+1))).symm)

#print axioms toNeighborhood_comp
#print axioms neighborhoodRestrictionMap_sections
#print axioms neighborhoodRestrictionComplex

end CodexAIGC.ProperBaseChange
