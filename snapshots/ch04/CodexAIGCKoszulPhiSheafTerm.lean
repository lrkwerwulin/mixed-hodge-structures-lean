import CodexAIGCKoszulPhiPresheaf

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulPhiSections

open NativeSheafCoefficients

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

set_option maxHeartbeats 450000 in
/-- The section map extends through sheafification and has the prescribed effect on generators. -/
def termMap (p q : ℕ) :
    {u : koszulTermSheaf D (p-q) q ⟶
        (restrict X.space (algebraMap ℚ ℂ)).obj (logarithmicFormSheaf D q) //
      ∀ (V : Opens X.space) (f : Fin (p-q) → HolomorphicFunction X V)
        (y : Fin q → DivisorialGroupRationalRaw D V),
        (u.hom.app (op V)).hom (((koszulTermUnit D (p-q) q).app (op V)).hom
          (koszulPureTensor D (p-q) q V f y)) =
        ((logSectionUnit D q).app (op V)).hom (koszulPhiValue D p q V f y)} := by
  let J := Opens.grothendieckTopology X.space
  let A := koszulTermPresheaf D (p-q) q
  let H := (restrict X.space (algebraMap ℚ ℂ)).obj (logarithmicFormSheaf D q)
  let R := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let a := presheafMap D p q
  let b := Functor.whiskerRight (logSectionUnit D q) R
  let adj := sheafificationAdjunction J (ModuleCat ℚ)
  let m := (adj.homEquiv A H).symm (a ≫ b)
  refine ⟨m, ?_⟩
  have he : koszulTermUnit D (p-q) q ≫ m.hom = a ≫ b :=
    (adj.homEquiv_unit A H m).symm.trans ((adj.homEquiv A H).apply_symm_apply (a ≫ b))
  intro V f y
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app he (op V))
    (koszulPureTensor D (p-q) q V f y)
  change (m.hom.app (op V)).hom (((koszulTermUnit D (p-q) q).app (op V)).hom
    (koszulPureTensor D (p-q) q V f y)) =
    ((logSectionUnit D q).app (op V)).hom (sectionMap D V (p-q) q
      (koszulPureTensor D (p-q) q V f y)) at hv
  rw [sectionMap_pure] at hv
  exact hv

end CodexAIGC.KoszulPhiSections

#print axioms CodexAIGC.KoszulPhiSections.termMap