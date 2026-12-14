import CodexAIGCSheafPullbackStalk
import Mathlib.Topology.Sheaves.Abelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.EmbeddingUnitStalk

theorem unit_isIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (hf : Topology.IsInducing f) (A : TopCat.Sheaf (ModuleCat R) T) (s : S) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat R) (f s)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom) := by
  let B := (TopCat.Sheaf.pullback (ModuleCat R) f).obj A
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A
  let q := (TopCat.Presheaf.stalkFunctor (ModuleCat R) (f s)).map η.hom
  let p := TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s
  let e := SheafPullbackStalk.iso R f A s
  haveI : IsIso p := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat R) hf B.obj s
  have hh : q ≫ (p ≫ e.hom) = 𝟙 _ := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hs
    change TopCat.Presheaf.germ A.obj V (f s) hs ≫
      ((TopCat.Presheaf.stalkFunctor (ModuleCat R) (f s)).map η.hom ≫
        (TopCat.Presheaf.stalkPushforward (ModuleCat R) f B.obj s ≫ e.hom)) = _
    rw [← Category.assoc,TopCat.Presheaf.stalkFunctor_map_germ,Category.assoc,
      ← Category.assoc (TopCat.Presheaf.germ _ _ _ _)]
    have hg := TopCat.Presheaf.stalkPushforward_germ (ModuleCat R) f B.obj V s hs
    calc
      _ = η.hom.app (op V) ≫
          (TopCat.Presheaf.germ B.obj (Opens.comap f.hom V) s hs ≫ e.hom) :=
        congrArg (fun t => η.hom.app (op V) ≫ (t ≫ e.hom)) hg
      _ = TopCat.Presheaf.germ A.obj V (f s) hs :=
        SheafPullbackStalk.germ_normalized R f A s V hs
      _ = _ := (Category.comp_id _).symm
  haveI : IsIso (q ≫ (p ≫ e.hom)) := by rw [hh]; infer_instance
  exact IsIso.of_isIso_comp_right q (p ≫ e.hom)

theorem kernel_zero (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (hf : Topology.IsInducing f) (A : TopCat.Sheaf (ModuleCat R) T) (s : S) :
    IsZero ((TopCat.Presheaf.stalkFunctor (ModuleCat R) (f s)).obj
      (kernel ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A)).obj) := by
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A
  let G := TopCat.Sheaf.forget (ModuleCat R) T ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat R) (f s)
  haveI : IsIso (G.map η) := unit_isIso R f hf A s
  exact IsZero.of_iso (isZero_kernel_of_mono (G.map η)) (asIso (kernelComparison η G))

end CodexAIGC.EmbeddingUnitStalk
