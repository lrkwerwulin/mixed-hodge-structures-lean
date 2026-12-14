import CodexAIGCGodementConstantDirectImageStalkModel
import CodexAIGCNormalTorusDirectImagePresheafStalk
import CodexAIGCNormalTorusCohomologyRank

/-! The claimed free stalk is for the original Godement direct-image
complex. The comparison uses the sheafification of ordinary cohomology
on inverse-image opens and the actual branch-labeled normal torus. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace

namespace CodexAIGC.Lemma49IntegralStalkFreeProof

open MixedHodge.PetersSteenbrink.Ch04 PuncturedPolydiskNormalHomotopy

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

def stalkIso (R : Type) [CommRing R] (m : ℕ) (x : X.space) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj
      ((godementDirectImageConstant R D).homology m).obj ≅
    ordinaryCohomology R (TopCat.of (NormalTorus (activeComponents D x))) (m : ℤ) := by
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat R) x
  let forgetSheaf := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat R)
  let P := localDirectImageCohomologyPresheaf R D.inclusion (m : ℤ)
  let f := localDirectImageCohomologyUnit R D.inclusion (m : ℤ)
  let e := GodementConstantDirectImageStalkModel.homologyIso R D (m : ℤ)
  let h := Classical.choice (localDirectImageCohomology_native R D.inclusion (m : ℤ))
  letI : IsIso (F.map f) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat R) P
  let c := Classical.choice (D.adapted x)
  let k := Classical.choose (SNCNormalTorusOrdinaryCohomology.directImagePresheafStalk R D c m)
  exact F.mapIso (forgetSheaf.mapIso e) ≪≫
    F.mapIso (forgetSheaf.mapIso h.symm) ≪≫ (asIso (F.map f)).symm ≪≫ k.symm

theorem integralStalkFree (m : ℕ) (x : X.space) :
    Nonempty (((TopCat.Presheaf.stalkFunctor (ModuleCat IntegerCoefficients) x).obj
      ((godementDirectImageConstant IntegerCoefficients D).homology m).obj)
      ≃ₗ[IntegerCoefficients]
        (Fin ((activeComponents D x).card.choose m) → IntegerCoefficients)) := by
  obtain ⟨e⟩ := NormalTorusCohomologyRank.ordinary IntegerCoefficients (activeComponents D x) m
  exact ⟨(stalkIso D IntegerCoefficients m x).toLinearEquiv.trans e⟩

end CodexAIGC.Lemma49IntegralStalkFreeProof

#print axioms CodexAIGC.Lemma49IntegralStalkFreeProof.stalkIso
#print axioms CodexAIGC.Lemma49IntegralStalkFreeProof.integralStalkFree
