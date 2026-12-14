import CodexAIGCPetersSteenbrinkCh04Foundations

/-! The existing constant sheaf maps and normalization laws used in
Chapters IV and V. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def constantSectionUnit (R : Type) [CommRing R] (T : TopCat) :
    (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R) ⟶ (constantSheaf R T).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app _

theorem exists_constantDirectImageUnit (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃! u : constantSheaf R T ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S),
      ∀ (V : Opens T) (r : R),
        (u.hom.app (op V)).hom (((constantSectionUnit R T).app (op V)).hom r) =
          (((constantSectionUnit R S).app
            (op (Opens.comap f.hom V))).hom r) := by
  let B := (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S)
  let v : (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R) ⟶ B.obj :=
    Functor.whiskerLeft (Opens.map f).op (constantSectionUnit R S)
  let E := (sheafificationAdjunction (Opens.grothendieckTopology T)
    (ModuleCat R)).homEquiv ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R)) B
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V r
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) r
  · intro u hu
    apply E.injective
    rw [E.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact hu V.unop r

def constantDirectImageUnit (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :=
  Classical.choose (exists_constantDirectImageUnit R f)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.CoefficientContinuousCore
open MixedHodge.PetersSteenbrink.Ch04

theorem exists_constantDirectImageUnit (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃! u : constantSheaf R T ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S),
      ∀ (V : Opens T) (r : R),
        (u.hom.app (op V)).hom (((constantSectionUnit R T).app (op V)).hom r) =
          (((constantSectionUnit R S).app
            (op (Opens.comap f.hom V))).hom r) :=
  MixedHodge.PetersSteenbrink.Ch04.exists_constantDirectImageUnit R f

def constantDirectImageUnit (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :=
  Classical.choose (exists_constantDirectImageUnit R f)

def sheafUnit (R : Type) [CommRing R] {Y X : TopCat} (f : Y ⟶ X) :
    constantSheaf R X ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R Y) :=
  constantDirectImageUnit R f

theorem sheafUnit_section (R : Type) [CommRing R] {Y X : TopCat}
    (f : Y ⟶ X) (V : Opens X) (r : R) :
    ((sheafUnit R f).hom.app (op V)).hom (((constantSectionUnit R X).app (op V)).hom r) =
      (((constantSectionUnit R Y).app (op (Opens.comap f.hom V))).hom r) :=
  (Classical.choose_spec (exists_constantDirectImageUnit R f)).1 V r

end CodexAIGC.CoefficientContinuousCore

namespace CodexAIGC.NormalizedConstantComposition
open MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R]

theorem map_ext (B : TopCat) (A : ModuleSheaf R B) (u v : constantSheaf R B ⟶ A)
    (h : ∀ (V : Opens B) (r : R),
      (u.hom.app (op V)).hom (((constantSectionUnit R B).app (op V)).hom r) =
        (v.hom.app (op V)).hom (((constantSectionUnit R B).app (op V)).hom r)) : u = v := by
  let E := (sheafificationAdjunction (Opens.grothendieckTopology B) (ModuleCat R)).homEquiv
    ((Functor.const (Opens B)ᵒᵖ).obj (ModuleCat.of R R)) A
  apply E.injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact h V.unop r

theorem sheaf_comp {S T B : TopCat} (f : S ⟶ T) (g : T ⟶ B)
    (u_f : constantSheaf R T ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S))
    (u_g : constantSheaf R B ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj (constantSheaf R T))
    (u_fg : constantSheaf R B ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).obj (constantSheaf R S))
    (hf : ∀ (V : Opens T) (r : R), (u_f.hom.app (op V)).hom
      (((constantSectionUnit R T).app (op V)).hom r) =
        ((constantSectionUnit R S).app (op (Opens.comap f.hom V))).hom r)
    (hg : ∀ (V : Opens B) (r : R), (u_g.hom.app (op V)).hom
      (((constantSectionUnit R B).app (op V)).hom r) =
        ((constantSectionUnit R T).app (op (Opens.comap g.hom V))).hom r)
    (hfg : ∀ (V : Opens B) (r : R), (u_fg.hom.app (op V)).hom
      (((constantSectionUnit R B).app (op V)).hom r) =
        ((constantSectionUnit R S).app (op (Opens.comap (f ≫ g).hom V))).hom r) :
    u_fg = u_g ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map u_f := by
  apply map_ext R B
  intro V r
  have hcomp : (((u_g ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map u_f).hom.app (op V)).hom)
      (((constantSectionUnit R B).app (op V)).hom r) =
        ((constantSectionUnit R S).app (op (Opens.comap (f ≫ g).hom V))).hom r := by
    change (u_f.hom.app (op (Opens.comap g.hom V))).hom
      ((u_g.hom.app (op V)).hom (((constantSectionUnit R B).app (op V)).hom r)) = _
    exact (congrArg (u_f.hom.app (op (Opens.comap g.hom V))).hom (hg V r)).trans
      (hf (Opens.comap g.hom V) r)
  exact (hfg V r).trans hcomp.symm

end CodexAIGC.NormalizedConstantComposition
