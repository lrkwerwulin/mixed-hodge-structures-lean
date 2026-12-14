import CodexAIGCKoszulConstructionBase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulPhiSections

/-- The differential on the original logarithmic sheaves acts on a section
coming from the presheaf by the original sectional derivative. -/
theorem logSectionUnit_d {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (q : ℕ) (V : Opens X.space) (a : LogarithmicForm D V q) :
    ((logDifferential D q).hom.app (op V)).hom (((logSectionUnit D q).app (op V)).hom a) =
      ((logSectionUnit D (q+1)).app (op V)).hom (logFormDerivative D V q a) := by
  let J := Opens.grothendieckTopology X.space
  let δ : logFormPresheaf D q ⟶ logFormPresheaf D (q+1) :=
    { app := fun W => ModuleCat.ofHom (logFormDerivative D W.unop q)
      naturality := by
        intro W T f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro b
        apply Subtype.ext
        exact LinearMap.congr_fun
          (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) q) b.val }
  have h := (sheafificationAdjunction J (ModuleCat ℂ)).unit.naturality δ
  change δ ≫ logSectionUnit D (q+1) = logSectionUnit D q ≫ (logDifferential D q).hom at h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) a).symm

end CodexAIGC.KoszulPhiSections

#print axioms CodexAIGC.KoszulPhiSections.logSectionUnit_d