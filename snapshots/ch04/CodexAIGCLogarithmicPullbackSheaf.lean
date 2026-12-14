import CodexAIGCLogarithmicPullbackCalculus
import CodexAIGCSec02ResidueCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.LogarithmicPullbackSheaf

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {X Y : AnalyticManifold} (DX : SimpleNormalCrossingDivisor X)
  (DY : SimpleNormalCrossingDivisor Y) (f : X.space ⟶ Y.space)
  (hf : IsHolomorphicMap X Y f) (hb : f ⁻¹' DY.support ⊆ DX.support)

def presheafMap (p : ℕ) : logFormPresheaf DY p ⟶
    (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).obj (logFormPresheaf DX p) where
  app V := ModuleCat.ofHom (LogarithmicPullbackSections.linear DX DY f hf hb V.unop p)
  naturality V W h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact LogarithmicPullbackCalculus.restriction DX DY f hf hb (leOfHom h.unop) p a

def sheafMap (p : ℕ) : logarithmicFormSheaf DY p ⟶
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj (logarithmicFormSheaf DX p) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).homEquiv _ _).symm
    (presheafMap DX DY f hf hb p ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (logSectionUnit DX p))

theorem unit_formula (p : ℕ) :
    logSectionUnit DY p ≫ (sheafMap DX DY f hf hb p).hom =
      presheafMap DX DY f hf hb p ≫
        (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (logSectionUnit DX p) := by
  exact ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
    (ModuleCat ℂ)).homEquiv _ _).apply_symm_apply _

theorem ext {p : ℕ} {A : ModuleSheaf ℂ Y.space}
    {g h : logarithmicFormSheaf DY p ⟶ A}
    (e : logSectionUnit DY p ≫ g.hom = logSectionUnit DY p ≫ h.hom) : g = h := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
    (ModuleCat ℂ)).homEquiv (logFormPresheaf DY p) A).injective
  exact e

private def presheafDifferential {Z : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor Z) (p : ℕ) : logFormPresheaf D p ⟶ logFormPresheaf D (p+1) where
  app V := ModuleCat.ofHom (logFormDerivative D V.unop p)
  naturality V W h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict Z (Set.inter_subset_inter_left _ (leOfHom h.unop)) p) a.val

private theorem unit_derivative {Z : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor Z) (p : ℕ) :
    logSectionUnit D p ≫ (logDifferential D p).hom =
      presheafDifferential D p ≫ logSectionUnit D (p+1) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Z.space)
    (ModuleCat ℂ)).unit.naturality (presheafDifferential D p)).symm

theorem derivative (p : ℕ) :
    logDifferential DY p ≫ sheafMap DX DY f hf hb (p+1) =
      sheafMap DX DY f hf hb p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map
        (logDifferential DX p) := by
  apply ext DY
  have hc : presheafDifferential DY p ≫ presheafMap DX DY f hf hb (p+1) =
      presheafMap DX DY f hf hb p ≫
        (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (presheafDifferential DX p) := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (LogarithmicPullbackCalculus.derivative DX DY f hf hb V.unop p a).symm
  change logSectionUnit DY p ≫ ((logDifferential DY p).hom ≫ (sheafMap DX DY f hf hb (p+1)).hom) =
    logSectionUnit DY p ≫ ((sheafMap DX DY f hf hb p).hom ≫
      (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (logDifferential DX p).hom)
  rw [← Category.assoc, unit_derivative, Category.assoc, unit_formula, ← Category.assoc, hc]
  rw [Category.assoc, ← Functor.map_comp, ← unit_derivative, Functor.map_comp, ← Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun t => t ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map
      (logDifferential DX p).hom) (unit_formula DX DY f hf hb p).symm

#print axioms derivative

end CodexAIGC.LogarithmicPullbackSheaf
