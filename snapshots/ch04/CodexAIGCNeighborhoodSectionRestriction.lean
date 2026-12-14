/-
The neighborhood-section comparison follows Stacks 09V3 in degree zero.
The normalization uses the project's native inverse-image adjunction.
-/
import CodexAIGCClosedFiberNeighborhoods
import CodexAIGCSheafPullbackStalk
import CodexAIGCNativeModuleSheafResolutions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ProperBaseChange

variable {X : TopCat.{0}} {R : Type} [CommRing R]
variable (A : X.Sheaf (ModuleCat.{0} R)) (K : Set X)

def subsetInclusion : TopCat.of K ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev restriction : (TopCat.of K).Sheaf (ModuleCat R) :=
  (TopCat.Sheaf.pullback (ModuleCat R) (subsetInclusion K)).obj A

/-- Restriction to the subset through the original inverse-image adjunction. -/
def restrictNeighborhoodSection (U : OpenNeighborhood K) :
    A.obj.obj (op U.val) ⟶ (restriction A K).obj.obj (op ⊤) :=
  let i := subsetInclusion K
  let r : (⊤ : Opens (TopCat.of K)) ⟶ (Opens.map i).obj U.val :=
    homOfLE fun z _ => U.property z.property
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i).unit.app A).hom.app
    (op U.val) ≫ (restriction A K).obj.map r.op

@[reassoc]
theorem restrictNeighborhoodSection_germ (U : OpenNeighborhood K) (x : K) :
    restrictNeighborhoodSection A K U ≫
      TopCat.Presheaf.Γgerm (restriction A K).obj x ≫
        (CodexAIGC.SheafPullbackStalk.iso R (subsetInclusion K) A x).hom =
      TopCat.Presheaf.germ A.obj U.val x.val (U.property x.property) := by
  let i := subsetInclusion K
  let B : TopCat.Presheaf (ModuleCat R) (TopCat.of K) := (restriction A K).obj
  let r : (⊤ : Opens (TopCat.of K)) ⟶ (Opens.map i).obj U.val :=
    homOfLE fun z _ => U.property z.property
  change (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i).unit.app A).hom.app
    (op U.val) ≫ B.map r.op) ≫ B.germ ⊤ x (by simp) ≫
      (CodexAIGC.SheafPullbackStalk.iso R i A x).hom = _
  rw [Category.assoc, B.germ_res_assoc]
  exact CodexAIGC.SheafPullbackStalk.germ_normalized R i A x U.val (U.property x.property)

theorem restrictNeighborhoodSection_naturality {U V : OpenNeighborhood K} (i : U ⟶ V) :
    A.obj.map ((neighborhoodInclusion K).map i).op ≫ restrictNeighborhoodSection A K U =
      restrictNeighborhoodSection A K V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let B := restriction A K
  apply TopCat.Presheaf.section_ext B
  intro x hx
  let j := subsetInclusion K
  let e := CodexAIGC.SheafPullbackStalk.iso R j A x
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  calc
    _ = A.presheaf.germ U.val x.val (U.property x.property)
        (A.obj.map ((neighborhoodInclusion K).map i).op a) :=
      ConcreteCategory.congr_hom (restrictNeighborhoodSection_germ A K U x) _
    _ = A.presheaf.germ V.val x.val (V.property x.property) a :=
      A.presheaf.germ_res_apply ((neighborhoodInclusion K).map i) x.val (U.property x.property) a
    _ = _ := (ConcreteCategory.congr_hom (restrictNeighborhoodSection_germ A K V x) a).symm

abbrev neighborhoodSections :=
  (neighborhoodInclusion K).op ⋙ A.obj

/-- Canonical map from the colimit of neighborhood sections to the global
sections of the native inverse-image sheaf on the subset. -/
def colimitRestrict :
    colimit (neighborhoodSections A K) ⟶ (restriction A K).obj.obj (op ⊤) :=
  colimit.desc (neighborhoodSections A K)
    { pt := _
      ι := { app := fun U => restrictNeighborhoodSection A K U.unop
             naturality := fun _ _ f =>
               (restrictNeighborhoodSection_naturality A K f.unop).trans (Category.comp_id _).symm } }

@[reassoc]
theorem colimitRestrict_ι (U : OpenNeighborhood K) :
    colimit.ι (neighborhoodSections A K) (op U) ≫ colimitRestrict A K =
      restrictNeighborhoodSection A K U := colimit.ι_desc _ _

private instance : IsFiltered (OpenNeighborhood K)ᵒᵖ where
  nonempty := ⟨op ⟨⊤, fun _ _ => trivial⟩⟩
  cocone_objs U V := by
    let W : OpenNeighborhood K := ⟨U.unop.val ⊓ V.unop.val,
      fun x hx => ⟨U.unop.property hx, V.unop.property hx⟩⟩
    let i : W ⟶ U.unop := homOfLE (show W.val ≤ U.unop.val from inf_le_left)
    let j : W ⟶ V.unop := homOfLE (show W.val ≤ V.unop.val from inf_le_right)
    exact ⟨op W, i.op, j.op, trivial⟩
  cocone_maps {_ V} _ _ := ⟨V, 𝟙 V, Subsingleton.elim _ _⟩

private theorem exists_restrict_eq {U V : OpenNeighborhood K}
    (a : A.obj.obj (op U.val)) (b : A.obj.obj (op V.val))
    (h : restrictNeighborhoodSection A K U a = restrictNeighborhoodSection A K V b) :
    ∃ (W : OpenNeighborhood K) (i : W ⟶ U) (j : W ⟶ V),
      A.obj.map ((neighborhoodInclusion K).map i).op a =
        A.obj.map ((neighborhoodInclusion K).map j).op b := by
  let B : TopCat.Presheaf (ModuleCat R) (TopCat.of K) := (restriction A K).obj
  have hg (x : K) : A.presheaf.germ U.val x.val (U.property x.property) a =
      A.presheaf.germ V.val x.val (V.property x.property) b := by
    let e := CodexAIGC.SheafPullbackStalk.iso R (subsetInclusion K) A x
    exact (ConcreteCategory.congr_hom (restrictNeighborhoodSection_germ A K U x) a).symm.trans
      ((congrArg (fun s => (B.Γgerm x ≫ e.hom) s) h).trans
        (ConcreteCategory.congr_hom (restrictNeighborhoodSection_germ A K V x) b))
  choose N hm i j hN using fun x : K =>
    A.presheaf.germ_eq x.val (U.property x.property) (V.property x.property) a b (hg x)
  let W : OpenNeighborhood K := ⟨iSup N, fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hm ⟨x, hx⟩⟩⟩
  let iU : W ⟶ U := homOfLE (show W.val ≤ U.val from iSup_le fun x => (i x).le)
  let iV : W ⟶ V := homOfLE (show W.val ≤ V.val from iSup_le fun x => (j x).le)
  refine ⟨W, iU, iV, ?_⟩
  apply TopCat.Presheaf.section_ext A
  intro y hy
  obtain ⟨x, hxy⟩ := Opens.mem_iSup.1 hy
  calc
    _ = A.presheaf.germ U.val y ((iU : W ⟶ U).le hy) a :=
      A.presheaf.germ_res_apply ((neighborhoodInclusion K).map iU) y hy a
    _ = A.presheaf.germ V.val y ((iV : W ⟶ V).le hy) b :=
      A.presheaf.germ_ext (N x) hxy (i x) (j x) (hN x)
    _ = _ := (A.presheaf.germ_res_apply ((neighborhoodInclusion K).map iV) y hy b).symm

/-- Equal restrictions to a subset agree on some neighborhood. -/
theorem injective_colimitRestrict : Function.Injective (colimitRestrict A K) := by
  intro a b h
  let G := neighborhoodSections A K
  have rep (t : ToType (colimit G)) :
      ∃ U : (OpenNeighborhood K)ᵒᵖ, ∃ s : ToType (G.obj U), colimit.ι G U s = t :=
    Types.jointly_surjective _ (isColimitOfPreserves (forget (ModuleCat R)) (colimit.isColimit G)) t
  obtain ⟨U, a, rfl⟩ := rep a
  obtain ⟨V, b, rfl⟩ := rep b
  have hab : restrictNeighborhoodSection A K U.unop a = restrictNeighborhoodSection A K V.unop b :=
    (ConcreteCategory.congr_hom (colimitRestrict_ι A K U.unop) a).symm.trans
      (h.trans (ConcreteCategory.congr_hom (colimitRestrict_ι A K V.unop) b))
  obtain ⟨W, i, j, hW⟩ := exists_restrict_eq A K a b hab
  exact (ConcreteCategory.congr_hom (colimit.w G i.op) a).symm.trans
    ((congrArg (fun s => colimit.ι G (op W) s) hW).trans
      (ConcreteCategory.congr_hom (colimit.w G j.op) b))

#print axioms restrictNeighborhoodSection_germ
#print axioms injective_colimitRestrict

end CodexAIGC.ProperBaseChange
