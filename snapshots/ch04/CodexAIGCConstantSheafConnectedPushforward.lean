import CodexAIGCConstantSheafConnectedSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.ConstantSheafConnectedPushforward
open MixedHodge.PetersSteenbrink.Ch04 CoefficientContinuousCore
open TopCat.Presheaf ConstantSheafConnectedSections
attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

private abbrev pushed : TopCat.Sheaf (ModuleCat R) T :=
  (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S)

private abbrev pushedPresheaf : TopCat.Presheaf (ModuleCat R) T := (pushed R f).obj

private abbrev pushedSection (W : Opens T) :
    ModuleCat.of R R ⟶ (pushed R f).obj.obj (op W) :=
  constantSection R S (Opens.comap f.hom W)

private theorem pushed_restrict {U W : Opens T} (i : W ⟶ U) (r : R) :
    (pushed R f).obj.map i.op (pushedSection R f U r) = pushedSection R f W r :=
  restriction R S ((Opens.map f).map i).le r

private def pushedGenerator (x : T) : ModuleCat.of R R ⟶ (pushedPresheaf R f).stalk x :=
  pushedSection R f ⊤ ≫ (pushedPresheaf R f).Γgerm x

private theorem germ_pushed (x : T) (W : Opens T) (hx : x ∈ W) (r : R) :
    (pushedPresheaf R f).germ W x hx (pushedSection R f W r) = pushedGenerator R f x r := by
  have h := (pushedPresheaf R f).germ_res_apply (homOfLE (show W ≤ ⊤ from le_top)) x hx
    (pushedSection R f ⊤ r)
  rw [pushed_restrict] at h
  exact h

variable (basis : ∀ x (U : Opens T), x ∈ U → ∃ W : Opens T, x ∈ W ∧ W ≤ U ∧
  IsConnected (Opens.comap f.hom W : Set S))

include basis in
private theorem pushedGenerator_bijective (x : T) :
    Function.Bijective (pushedGenerator R f x) := by
  let F := pushedPresheaf R f
  constructor
  · intro a b hab
    change F.Γgerm x (pushedSection R f ⊤ a) = F.Γgerm x (pushedSection R f ⊤ b) at hab
    obtain ⟨U, hxU, i, j, hu⟩ := F.germ_eq x (by simp) (by simp) _ _ hab
    obtain ⟨W, _, hWU, hc⟩ := basis x U hxU
    have hU : (Opens.comap f.hom U : Set S).Nonempty := hc.nonempty.mono (fun _ hs => hWU hs)
    apply constantSection_injective R S (Opens.comap f.hom U) hU
    exact (pushed_restrict R f i a).symm.trans (hu.trans (pushed_restrict R f j b))
  · intro a
    obtain ⟨U, hxU, s, hs⟩ := F.exists_germ_eq a
    obtain ⟨W, hxW, hWU, hc⟩ := basis x U hxU
    let t := F.map (homOfLE hWU).op s
    obtain ⟨r, hr⟩ := constantSection_surjective R S (Opens.comap f.hom W) hc t
    refine ⟨r, (germ_pushed R f x W hxW r).symm.trans ?_⟩
    exact (congrArg (F.germ W x hxW) hr).trans
      ((F.germ_res_apply (homOfLE hWU) x hxW s).trans hs)

include basis in
theorem unit_isIso : IsIso (sheafUnit R f) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (sheafUnit R f)).2
  intro x
  let U : Opens T := ⊤
  have hx : x ∈ U := by simp [U]
  let g := generator R T x U hx
  let φ := (stalkFunctor (ModuleCat R) x).map (sheafUnit R f).hom
  haveI : IsIso g := generator_iso R T x U hx
  haveI : IsIso (pushedGenerator R f x) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (pushedGenerator_bijective R f basis x)
  have hh : g ≫ φ = pushedGenerator R f x := by
    have hcomm : TopCat.Presheaf.germ (constantSheaf R T).obj U x hx ≫ φ =
        (sheafUnit R f).hom.app (op U) ≫ (pushedPresheaf R f).germ U x hx :=
      stalkFunctor_map_germ U x hx (sheafUnit R f).hom
    change ((constantSectionUnit R T).app (op U) ≫
      TopCat.Presheaf.germ (constantSheaf R T).obj U x hx) ≫ φ = _
    rw [Category.assoc, hcomm]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact congrArg ((pushedPresheaf R f).germ U x hx) (sheafUnit_section R f U r)
  have he : φ = inv g ≫ pushedGenerator R f x := by
    rw [← hh]
    simp
  change IsIso φ
  rw [he]
  infer_instance

end CodexAIGC.ConstantSheafConnectedPushforward
