import CodexAIGCKoszulDlogRestriction
import CodexAIGCKoszulWedgeRestriction
import CodexAIGCKoszulPhiSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open scoped BigOperators
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulPhiSections

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem value_restrict {V W : Opens X.space} (h : W ≤ V) (p q : ℕ)
    (f : Fin (p-q) → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V) :
    logFormRestrict D h q (koszulPhiValue D p q V f y) =
      koszulPhiValue D p q W (fun i => functionRestrict X h (f i))
        (fun i => rationalGroupRestriction D h (y i)) := by
  unfold koszulPhiValue
  rw [map_smul, coefficient_restrict, map_prod, wedgeMany_restrict]
  simp only [KoszulDlog.rational_restrict]

set_option maxHeartbeats 450000 in
/-- The section map on the original Koszul terms forms a morphism of presheaves. -/
def presheafMap (p q : ℕ) :
    koszulTermPresheaf D (p-q) q ⟶
      logFormPresheaf D q ⋙ ModuleCat.restrictScalars (algebraMap ℚ ℂ) where
  app V := by
    change ModuleCat.of ℚ (KoszulRawTerm D (p-q) q V.unop) ⟶
      ModuleCat.of ℚ (LogarithmicForm D V.unop q)
    exact ModuleCat.ofHom (sectionMap D V.unop (p-q) q)
  naturality := by
    intro U V a
    let h : V.unop ≤ U.unop := leOfHom a.unop
    apply ModuleCat.hom_ext
    apply SymmetricPowerMap.tensor_ext
    intro f y
    change sectionMap D V.unop (p-q) q ((Classical.choose (exists_koszulRawRestriction D (p-q) q h))
        (koszulPureTensor D (p-q) q U.unop f y)) =
      logFormRestrict D h q (sectionMap D U.unop (p-q) q (koszulPureTensor D (p-q) q U.unop f y))
    rw [(Classical.choose_spec (exists_koszulRawRestriction D (p-q) q h)).1,
      sectionMap_pure, sectionMap_pure]
    exact (value_restrict D h p q f y).symm

end CodexAIGC.KoszulPhiSections

#print axioms CodexAIGC.KoszulPhiSections.presheafMap