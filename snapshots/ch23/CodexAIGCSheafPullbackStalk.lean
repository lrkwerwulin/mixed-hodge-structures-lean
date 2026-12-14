import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.SheafPullbackStalk

universe u

theorem comparison_unit (R : Type u) [CommRing R] {S T : TopCat.{u}}
    (f : S ⟶ T) (A : TopCat.Sheaf (ModuleCat.{u} R) T) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app A).hom ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map
          (((TopCat.Sheaf.pullbackIso (ModuleCat.{u} R) f).app A).hom.hom) =
      (TopCat.Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app A.obj ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map
          ((sheafificationAdjunction (Opens.grothendieckTopology S) (ModuleCat.{u} R)).unit.app
            ((TopCat.Presheaf.pullback (ModuleCat.{u} R) f).obj A.obj)) := by
  let J := Opens.grothendieckTopology T
  let K := Opens.grothendieckTopology S
  let adj₁ := (Opens.map f).sheafAdjunctionContinuous (ModuleCat.{u} R) J K
  let adj₂ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map f) (ModuleCat.{u} R) J K
  have h := Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ A
  have h' := congrArg (fun t => t.hom) h
  change _ = (adj₂.unit.app A).hom at h'
  refine h'.trans ?_
  have hh := Adjunction.map_restrictFullyFaithful_unit_app
    (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) (ModuleCat.{u} R) J K)
    (R := (Opens.map f).sheafPushforwardContinuous (ModuleCat.{u} R) J K)
    (((Opens.map f).op.lanAdjunction (ModuleCat.{u} R)).comp
      (sheafificationAdjunction K (ModuleCat.{u} R)))
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} R)) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _) A
  exact hh.trans (by
    change ((((Opens.map f).op.lanAdjunction (ModuleCat.{u} R)).comp
      (sheafificationAdjunction K (ModuleCat.{u} R))).unit.app A.obj) ≫
      (sheafToPresheaf K (ModuleCat.{u} R) ⋙ TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map
        (𝟙 _) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.comp_id _).trans (Adjunction.comp_unit_app _ _ A.obj))

def iso (R : Type u) [CommRing R] {S T : TopCat.{u}}
    (f : S ⟶ T) (A : TopCat.Sheaf (ModuleCat.{u} R) T) (s : S) :
    TopCat.Presheaf.stalk ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj A).obj s ≅ TopCat.Presheaf.stalk A.obj (f s) := by
  let P : (Opens S)ᵒᵖ ⥤ ModuleCat.{u} R := (TopCat.Presheaf.pullback (ModuleCat.{u} R) f).obj A.obj
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) s
  let η := (sheafificationAdjunction (Opens.grothendieckTopology S) (ModuleCat.{u} R)).unit.app P
  letI : IsIso (F.map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat.{u} R) P
  let σ := (TopCat.Sheaf.pullbackIso (ModuleCat.{u} R) f).app A
  exact F.mapIso ((sheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat.{u} R)).mapIso σ) ≪≫
    (TopCat.Presheaf.stalkPullbackIso (ModuleCat.{u} R) f A.obj s ≪≫ asIso (F.map η)).symm

theorem germ_normalized (R : Type u) [CommRing R] {S T : TopCat.{u}}
    (f : S ⟶ T) (A : TopCat.Sheaf (ModuleCat.{u} R) T) (s : S)
    (V : Opens T) (hs : f s ∈ V) :
    (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app A).hom.app (op V)) ≫
      (TopCat.Presheaf.germ ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj A).obj) (Opens.comap f.hom V) s hs ≫
      (iso R f A s).hom = (TopCat.Presheaf.germ A.obj) V (f s) hs := by
  let P : (Opens S)ᵒᵖ ⥤ ModuleCat.{u} R := (TopCat.Presheaf.pullback (ModuleCat.{u} R) f).obj A.obj
  let Q : (Opens S)ᵒᵖ ⥤ ModuleCat.{u} R :=
    ((presheafToSheaf (Opens.grothendieckTopology S) (ModuleCat.{u} R)).obj P).obj
  let B := (TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj A
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) s
  let η := (sheafificationAdjunction (Opens.grothendieckTopology S) (ModuleCat.{u} R)).unit.app P
  letI : IsIso (F.map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat.{u} R) P
  let σ := (TopCat.Sheaf.pullbackIso (ModuleCat.{u} R) f).app A
  let es := F.mapIso ((sheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat.{u} R)).mapIso σ)
  let ep := TopCat.Presheaf.stalkPullbackIso (ModuleCat.{u} R) f A.obj s ≪≫ asIso (F.map η)
  let U := Opens.comap f.hom V
  let H := ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app A).hom.app (op V)
  let pH := (TopCat.Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app A.obj |>.app (op V)
  have hσ : (TopCat.Presheaf.germ B.obj) U s hs ≫ es.hom = σ.hom.hom.app (op U) ≫ (TopCat.Presheaf.germ Q) U s hs :=
    TopCat.Presheaf.stalkFunctor_map_germ U s hs σ.hom.hom
  have hη : (TopCat.Presheaf.germ P) U s hs ≫ F.map η = η.app (op U) ≫ (TopCat.Presheaf.germ Q) U s hs :=
    TopCat.Presheaf.stalkFunctor_map_germ U s hs η
  have hP : (TopCat.Presheaf.germ A.obj) V (f s) hs ≫
      (TopCat.Presheaf.stalkPullbackIso (ModuleCat.{u} R) f A.obj s).hom = pH ≫ (TopCat.Presheaf.germ P) U s hs :=
    TopCat.Presheaf.germ_stalkPullbackHom (ModuleCat.{u} R) f A.obj s V hs
  have hc : H ≫ σ.hom.hom.app (op U) = pH ≫ η.app (op U) :=
    NatTrans.congr_app (comparison_unit R f A) (op V)
  have hp : (TopCat.Presheaf.germ A.obj) V (f s) hs ≫ ep.hom = pH ≫ η.app (op U) ≫ (TopCat.Presheaf.germ Q) U s hs := by
    change (TopCat.Presheaf.germ A.obj) V (f s) hs ≫
      ((TopCat.Presheaf.stalkPullbackIso (ModuleCat.{u} R) f A.obj s).hom ≫ F.map η) = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ F.map η) hP).trans
        ((Category.assoc _ _ _).trans (congrArg (fun t => pH ≫ t) hη)))
  have hh : H ≫ (TopCat.Presheaf.germ B.obj) U s hs ≫ es.hom = (TopCat.Presheaf.germ A.obj) V (f s) hs ≫ ep.hom := by
    exact (congrArg (fun t => H ≫ t) hσ).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ (TopCat.Presheaf.germ Q) U s hs) hc).trans
          ((Category.assoc _ _ _).trans hp.symm)))
  apply (cancel_mono ep.hom).1
  change (H ≫ (TopCat.Presheaf.germ B.obj) U s hs ≫ (es.hom ≫ ep.inv)) ≫ ep.hom = _
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hh

end CodexAIGC.SheafPullbackStalk
