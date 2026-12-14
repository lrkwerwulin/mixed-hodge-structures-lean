import CodexAIGCHolomorphicPullbackCalculus

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicPullbackSheaf
open MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)

def presheafMap (p : ℕ) : holomorphicFormPresheaf Y p ⟶
    (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).obj (holomorphicFormPresheaf X p) where
  app V := ModuleCat.ofHom (HolomorphicPullbackForms.linear f hf V.unop p)
  naturality V W h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact HolomorphicPullbackCalculus.restriction f hf (leOfHom h.unop) a

def unit (X : AnalyticManifold) (p : ℕ) :
    holomorphicFormPresheaf X p ⟶ (holomorphicFormSheaf X p).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app _

def sheafMap (p : ℕ) : holomorphicFormSheaf Y p ⟶
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj (holomorphicFormSheaf X p) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).homEquiv _ _).symm
    (presheafMap f hf p ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (unit X p))

theorem unit_formula (p : ℕ) :
    unit Y p ≫ (sheafMap f hf p).hom =
      presheafMap f hf p ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (unit X p) := by
  exact ((sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).homEquiv _ _).apply_symm_apply _

theorem ext {p : ℕ} {A : ModuleSheaf ℂ Y.space}
    {g h : holomorphicFormSheaf Y p ⟶ A}
    (e : unit Y p ≫ g.hom = unit Y p ≫ h.hom) : g = h := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
    (ModuleCat ℂ)).homEquiv (holomorphicFormPresheaf Y p) A).injective
  exact e

theorem derivative (p : ℕ) :
    holomorphicDifferential Y p ≫ sheafMap f hf (p+1) =
      sheafMap f hf p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map
        (holomorphicDifferential X p) := by
  apply ext (Y := Y)
  let dY : holomorphicFormPresheaf Y p ⟶ holomorphicFormPresheaf Y (p+1) :=
    { app := fun V => ModuleCat.ofHom (formDerivative Y V.unop p)
      naturality := by
        intro V W h
        apply ModuleCat.hom_ext
        exact formDerivative_restrict Y (leOfHom h.unop) p }
  let dX : holomorphicFormPresheaf X p ⟶ holomorphicFormPresheaf X (p+1) :=
    { app := fun V => ModuleCat.ofHom (formDerivative X V.unop p)
      naturality := by
        intro V W h
        apply ModuleCat.hom_ext
        exact formDerivative_restrict X (leOfHom h.unop) p }
  have hY : unit Y p ≫ (holomorphicDifferential Y p).hom = dY ≫ unit Y (p+1) :=
    ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
      (ModuleCat ℂ)).unit.naturality dY).symm
  have hX : unit X p ≫ (holomorphicDifferential X p).hom = dX ≫ unit X (p+1) :=
    ((sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℂ)).unit.naturality dX).symm
  have hc : dY ≫ presheafMap f hf (p+1) =
      presheafMap f hf p ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map dX := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (HolomorphicPullbackCalculus.derivative f hf a).symm
  change unit Y p ≫ ((holomorphicDifferential Y p).hom ≫ (sheafMap f hf (p+1)).hom) =
    unit Y p ≫ ((sheafMap f hf p).hom ≫
      (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (holomorphicDifferential X p).hom)
  rw [← Category.assoc,hY,Category.assoc,unit_formula,← Category.assoc,hc]
  rw [Category.assoc,← Functor.map_comp,← hX,Functor.map_comp,← Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun t => t ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map
      (holomorphicDifferential X p).hom) (unit_formula f hf p).symm

end CodexAIGC.HolomorphicPullbackSheaf
