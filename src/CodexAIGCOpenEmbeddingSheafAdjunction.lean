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

def adj (R : Type) [CommRing R] {S T : TopCat.{0}} {f : S ⟶ T}
    (hf : Topology.IsOpenEmbedding f) :
    hf.sheafPullback (ModuleCat.{0} R) ⊣ TopCat.Sheaf.pushforward (ModuleCat R) f :=
  (Adjunction.whiskerLeft (ModuleCat R) hf.isOpenMap.adjunction.op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat R))
    (Iso.refl _) (Iso.refl _)

theorem unit_app (R : Type) [CommRing R] {S T : TopCat.{0}} {f : S ⟶ T}
    (hf : Topology.IsOpenEmbedding f) (A : TopCat.Sheaf (ModuleCat.{0} R) T) (V : Opens T) :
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

theorem open_unit_isIso (R : Type) [CommRing R] {T : TopCat.{0}} (O : Opens T)
    (A : TopCat.Sheaf (ModuleCat.{0} R) T) :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').unit.app A).hom.app
      (op O)) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion'
  let b := adj R O.isOpenEmbedding
  let σ := (Adjunction.leftAdjointUniq a b).app A
  have h := NatTrans.congr_app (congrArg (fun t => t.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app a b A)) (op O)
  let c := ((a.unit.app A).hom.app (op O))
  let d := σ.hom.hom.app (op ((Opens.map O.inclusion').obj O))
  haveI : IsIso σ.hom.hom :=
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of O)) (ModuleCat R)).map_isIso σ.hom
  haveI : IsIso d := by dsimp [d]; infer_instance
  have hb : IsIso ((b.unit.app A).hom.app (op O)) := by
    change IsIso (((adj R O.isOpenEmbedding).unit.app A).hom.app (op O))
    rw [unit_app, Opens.adjunction_counit_app_self]
    infer_instance
  have hd : c ≫ d = (b.unit.app A).hom.app (op O) := h
  haveI : IsIso (c ≫ d) := by rw [hd]; exact hb
  exact IsIso.of_isIso_comp_right c d

end CodexAIGC.OpenEmbeddingSheafAdjunction
