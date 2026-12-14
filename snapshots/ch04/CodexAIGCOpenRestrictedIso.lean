import CodexAIGCOpenEmbeddingSheafAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.OpenRestrictedIso

theorem pullback_isIso (R : Type) [CommRing R] {T : TopCat.{0}} (O : Opens T)
    {A B : TopCat.Sheaf (ModuleCat.{0} R) T} (u : A ⟶ B)
    (h : ∀ V : Opens T, V ≤ O → IsIso (u.hom.app (op V))) :
    IsIso ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').map u) := by
  let G := O.isOpenEmbedding.sheafPullback (ModuleCat R)
  let F := TopCat.Sheaf.pullback (ModuleCat R) O.inclusion'
  let P := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of O)) (ModuleCat R)
  haveI : IsIso (P.map (G.map u)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun V => ?_
    let U := O.isOpenEmbedding.functor.obj V.unop
    have hU : U ≤ O := by
      rintro x ⟨y, _, rfl⟩
      exact y.property
    change IsIso (u.hom.app (op U))
    exact h U hU
  let hP : P.FullyFaithful := fullyFaithfulSheafToPresheaf _ _
  haveI : IsIso (G.map u) := hP.isIso_of_isIso_map (G.map u)
  let e := O.isOpenEmbedding.sheafPullbackIso (ModuleCat R)
  have hnat : F.map u ≫ e.hom.app B = e.hom.app A ≫ G.map u := e.hom.naturality u
  letI : IsIso (F.map u ≫ e.hom.app B) := by rw [hnat]; infer_instance
  exact IsIso.of_isIso_comp_right (F.map u) (e.hom.app B)

end CodexAIGC.OpenRestrictedIso

#print axioms CodexAIGC.OpenRestrictedIso.pullback_isIso
