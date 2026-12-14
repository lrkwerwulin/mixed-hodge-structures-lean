import CodexAIGCCompactSectionRestriction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ProperBaseChange

variable {X Y : TopCat.{0}} {R : Type} [CommRing R]
variable (f : X ⟶ Y) (y : Y)

abbrev fiber := (f ⁻¹' ({y} : Set Y) : Set X)

def preimageOpen (V : Opens Y) (hy : y ∈ V) : OpenNeighborhood (fiber f y) :=
  (preimageNeighborhood f y).obj ⟨V, hy⟩

/-- The degree-zero proper base change isomorphism for the project's
native module sheaves. -/
def fiberSectionsIso [T2Space X] (hf : IsClosedMap f) (hK : IsCompact (fiber f y))
    (A : X.Sheaf (ModuleCat.{0} R)) :
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A).presheaf.stalk y ≅
      (restriction A (fiber f y)).obj.obj (op ⊤) := by
  letI := isIso_colimitRestrict A (fiber f y) hK
  exact stalkPushforwardIso f y hf A.obj ≪≫ asIso (colimitRestrict A (fiber f y))

@[reassoc]
theorem germ_comp_fiberSectionsIso [T2Space X] (hf : IsClosedMap f)
    (hK : IsCompact (fiber f y)) (A : X.Sheaf (ModuleCat.{0} R)) (V : Opens Y) (hy : y ∈ V) :
    TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A).obj V y hy ≫
      (fiberSectionsIso f y hf hK A).hom =
        restrictNeighborhoodSection A (fiber f y) (preimageOpen f y V hy) := by
  change TopCat.Presheaf.germ ((TopCat.Presheaf.pushforward (ModuleCat R) f).obj A.obj) V y hy ≫
    (stalkPushforwardIso f y hf A.obj).hom ≫ colimitRestrict A (fiber f y) = _
  rw [germ_comp_stalkPushforwardIso_assoc]
  exact colimitRestrict_ι A (fiber f y) (preimageOpen f y V hy)

private theorem neighborhoodRestriction_comm {A B : X.Sheaf (ModuleCat.{0} R)} (a : A ⟶ B)
    {K : Set X} (U : OpenNeighborhood K) :
    a.hom.app (op U.val) ≫ restrictNeighborhoodSection B K U =
      restrictNeighborhoodSection A K U ≫
        ((TopCat.Sheaf.pullback (ModuleCat R) (subsetInclusion K)).map a).hom.app (op ⊤) := by
  let j := subsetInclusion K
  let E := TopCat.Sheaf.pullback (ModuleCat R) j
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) j).unit
  let r : (⊤ : Opens (TopCat.of K)) ⟶ (Opens.map j).obj U.val :=
    homOfLE fun z _ => U.property z.property
  have hη : a.hom.app (op U.val) ≫ (η.app B).hom.app (op U.val) =
      (η.app A).hom.app (op U.val) ≫ (E.map a).hom.app (op ((Opens.map j).obj U.val)) :=
    NatTrans.congr_app (congrArg (fun t => t.hom) (η.naturality a)) (op U.val)
  change a.hom.app (op U.val) ≫ (η.app B).hom.app (op U.val) ≫ (E.obj B).obj.map r.op =
    ((η.app A).hom.app (op U.val) ≫ (E.obj A).obj.map r.op) ≫ (E.map a).hom.app (op ⊤)
  rw [← Category.assoc, hη, Category.assoc, Category.assoc]
  exact congrArg (fun z => (η.app A).hom.app (op U.val) ≫ z) ((E.map a).hom.naturality r.op).symm

/-- The comparison commutes with morphisms of ambient sheaves. -/
theorem fiberSectionsIso_naturality [T2Space X] (hf : IsClosedMap f)
    (hK : IsCompact (fiber f y)) {A B : X.Sheaf (ModuleCat.{0} R)} (a : A ⟶ B) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) y).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).map a).hom ≫
        (fiberSectionsIso f y hf hK B).hom =
      (fiberSectionsIso f y hf hK A).hom ≫
        ((TopCat.Sheaf.pullback (ModuleCat R) (subsetInclusion (fiber f y))).map a).hom.app
          (op ⊤) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  apply TopCat.Presheaf.stalk_hom_ext (P.obj A).obj
  intro V hy
  let U := preimageOpen f y V hy
  calc
    _ = (P.map a).hom.app (op V) ≫ restrictNeighborhoodSection B (fiber f y) U := by
      rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, germ_comp_fiberSectionsIso]
    _ = restrictNeighborhoodSection A (fiber f y) U ≫
        ((TopCat.Sheaf.pullback (ModuleCat R) (subsetInclusion (fiber f y))).map a).hom.app
          (op ⊤) := neighborhoodRestriction_comm a U
    _ = _ := (germ_comp_fiberSectionsIso_assoc f y hf hK A V hy _).symm

#print axioms germ_comp_fiberSectionsIso
#print axioms fiberSectionsIso_naturality

end CodexAIGC.ProperBaseChange
