import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Opposites

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.OpenEmbeddingSheafAdjunction

universe u

def adj (R : Type u) [CommRing R] {S T : TopCat.{u}} {f : S ⟶ T}
    (hf : Topology.IsOpenEmbedding f) :
    hf.sheafPullback (ModuleCat.{u} R) ⊣ TopCat.Sheaf.pushforward (ModuleCat R) f :=
  (Adjunction.whiskerLeft (ModuleCat R) hf.isOpenMap.adjunction.op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat R))
    (Iso.refl _) (Iso.refl _)

theorem unit_app (R : Type u) [CommRing R] {S T : TopCat.{u}} {f : S ⟶ T}
    (hf : Topology.IsOpenEmbedding f) (A : TopCat.Sheaf (ModuleCat.{u} R) T) (V : Opens T) :
    ((adj R hf).unit.app A).hom.app (op V) =
      A.obj.map (hf.isOpenMap.adjunction.counit.app V).op := by
  let a := Adjunction.whiskerLeft (ModuleCat R) hf.isOpenMap.adjunction.op
  have hh := Adjunction.map_restrictFullyFaithful_unit_app
    (L := hf.sheafPullback (ModuleCat R)) (R := TopCat.Sheaf.pushforward (ModuleCat R) f)
    a (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat R))
    (Iso.refl _) (Iso.refl _) A
  have h0 : ((adj R hf).unit.app A).hom = a.unit.app A.obj := by
    exact hh.trans (by
      change a.unit.app A.obj ≫ (TopCat.Presheaf.pushforward (ModuleCat R) f).map (𝟙 _) ≫ 𝟙 _ = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact Category.comp_id _)
  simpa only [a, Adjunction.whiskerLeft_unit_app_app, Adjunction.op, NatTrans.op] using
    NatTrans.congr_app h0 (op V)

private theorem unit_app_isIso_of_counit (R : Type u) [CommRing R] {S T : TopCat.{u}}
    {f : S ⟶ T} (hf : Topology.IsOpenEmbedding f)
    (A : TopCat.Sheaf (ModuleCat.{u} R) T) (V : Opens T)
    [IsIso (hf.isOpenMap.adjunction.counit.app V)] :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app
      (op V)) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f
  let b := adj R hf
  let σ := (Adjunction.leftAdjointUniq a b).app A
  have h := NatTrans.congr_app (congrArg (fun t => t.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app a b A)) (op V)
  let c := ((a.unit.app A).hom.app (op V))
  let d := σ.hom.hom.app (op ((Opens.map f).obj V))
  haveI : IsIso σ.hom.hom :=
    (sheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat R)).map_isIso σ.hom
  haveI : IsIso d := by dsimp [d]; infer_instance
  have hb : IsIso ((b.unit.app A).hom.app (op V)) := by
    change IsIso (((adj R hf).unit.app A).hom.app (op V))
    rw [unit_app]
    infer_instance
  have hd : c ≫ d = (b.unit.app A).hom.app (op V) := h
  haveI : IsIso (c ≫ d) := by rw [hd]; exact hb
  exact IsIso.of_isIso_comp_right c d

/-- The unit evaluated on the image of an open set under an open
embedding is an isomorphism. -/
theorem unit_app_on_image_isIso (R : Type u) [CommRing R] {S T : TopCat.{u}}
    {f : S ⟶ T} (hf : Topology.IsOpenEmbedding f) (A : TopCat.Sheaf (ModuleCat.{u} R) T)
    (W : Opens S) :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app
      (op (hf.functor.obj W))) := by
  have hc : hf.isOpenMap.adjunction.counit.app (hf.functor.obj W) =
      eqToHom (congrArg hf.functor.obj (Opens.map_functor_eq' f hf W)) :=
    Subsingleton.elim _ _
  letI : IsIso (hf.isOpenMap.adjunction.counit.app (hf.functor.obj W)) := by
    rw [hc]
    infer_instance
  exact unit_app_isIso_of_counit R hf A (hf.functor.obj W)

theorem open_unit_isIso (R : Type u) [CommRing R] {T : TopCat.{u}} (O : Opens T)
    (A : TopCat.Sheaf (ModuleCat.{u} R) T) :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').unit.app A).hom.app
      (op O)) := by
  letI : IsIso (O.isOpenEmbedding.isOpenMap.adjunction.counit.app O) := by
    rw [Opens.adjunction_counit_app_self]
    infer_instance
  exact unit_app_isIso_of_counit R O.isOpenEmbedding A O

end CodexAIGC.OpenEmbeddingSheafAdjunction
