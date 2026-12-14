import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.SheafifiedStalkDesc
variable (R : Type) [CommRing R] (T : TopCat)

theorem exists_unique (P : TopCat.Presheaf (ModuleCat.{0} R) T) (s : T) (M : ModuleCat R)
    (a : ∀ (V : Opens T), s ∈ V → (P.obj (op V) ⟶ M))
    (ha : ∀ (V W : Opens T) (hs : s ∈ V) (h : V ≤ W),
      P.map (homOfLE h).op ≫ a V hs = a W (h hs)) :
    let Q := (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj P
    let eta : P ⟶ Q.obj := (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app P
    ∃! u : TopCat.Presheaf.stalk Q.obj s ⟶ M, ∀ (V : Opens T) (hs : s ∈ V),
      eta.app (op V) ≫ TopCat.Presheaf.germ Q.obj V s hs ≫ u = a V hs := by
  let Q := (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj P
  let eta : P ⟶ Q.obj := (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app P
  let D := (OpenNhds.inclusion s).op ⋙ P
  let c : Cocone D :=
    { pt := M
      ι := {
        app := fun V => a V.unop.val V.unop.property
        naturality := by
          intro V W i
          change P.map (homOfLE (leOfHom i.unop)).op ≫ a W.unop.val W.unop.property =
            a V.unop.val V.unop.property ≫ 𝟙 M
          have h := ha W.unop.val V.unop.val W.unop.property (leOfHom i.unop)
          rw [Category.comp_id]
          exact h } }
  let d : P.stalk s ⟶ M := colimit.desc D c
  have hd (V : Opens T) (hs : s ∈ V) : P.germ V s hs ≫ d = a V hs :=
    colimit.ι_desc c (op (⟨V,hs⟩ : OpenNhds s))
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat R) s
  letI : IsIso (F.map eta) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat R) P
  let u : TopCat.Presheaf.stalk Q.obj s ⟶ M := inv (F.map eta) ≫ d
  have hu (V : Opens T) (hs : s ∈ V) : eta.app (op V) ≫ TopCat.Presheaf.germ Q.obj V s hs ≫ u = a V hs := by
    rw [← Category.assoc,← TopCat.Presheaf.stalkFunctor_map_germ]
    change (P.germ V s hs ≫ F.map eta) ≫ inv (F.map eta) ≫ d = a V hs
    rw [Category.assoc,IsIso.hom_inv_id_assoc]
    exact hd V hs
  refine ⟨u,hu,?_⟩
  intro v hv
  apply (cancel_epi (F.map eta)).1
  apply TopCat.Presheaf.stalk_hom_ext P
  intro V hs
  have hn := TopCat.Presheaf.stalkFunctor_map_germ V s hs eta
  have hv' := congrArg (fun m => m ≫ v) hn
  have hu' := congrArg (fun m => m ≫ u) hn
  simp only [Category.assoc] at hv' hu'
  exact hv'.trans ((hv V hs).trans ((hu V hs).symm.trans hu'.symm))

end CodexAIGC.SheafifiedStalkDesc
