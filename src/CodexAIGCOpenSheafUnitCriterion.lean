import CodexAIGCOpenEmbeddingSheafAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.OpenSheafUnitCriterion

theorem isIso (R : Type) [CommRing R] {T : TopCat.{0}} (O : Opens T)
    (A : TopCat.Sheaf (ModuleCat.{0} R) T)
    (h : ∀ V : Opens T, IsIso (A.obj.map (O.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').unit.app A) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion'
  let b := OpenEmbeddingSheafAdjunction.adj R O.isOpenEmbedding
  haveI (V : (Opens T)ᵒᵖ) : IsIso (((b.unit.app A).hom).app V) := by
    rw [OpenEmbeddingSheafAdjunction.unit_app]
    exact h V.unop
  haveI : IsIso (b.unit.app A).hom := NatIso.isIso_of_isIso_app _
  let F := sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R)
  letI : F.ReflectsIsomorphisms :=
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R)).reflectsIsomorphisms
  haveI : IsIso (F.map (b.unit.app A)) := by
    change IsIso (b.unit.app A).hom
    infer_instance
  haveI : IsIso (b.unit.app A) := isIso_of_reflects_iso (b.unit.app A) F
  let σ := (Adjunction.leftAdjointUniq a b).app A
  let u := a.unit.app A
  let v := (TopCat.Sheaf.pushforward (ModuleCat R) O.inclusion').map σ.hom
  have hv : u ≫ v = b.unit.app A := Adjunction.unit_leftAdjointUniq_hom_app a b A
  haveI : IsIso (u ≫ v) := by rw [hv]; infer_instance
  exact IsIso.of_isIso_comp_right u v

end CodexAIGC.OpenSheafUnitCriterion
