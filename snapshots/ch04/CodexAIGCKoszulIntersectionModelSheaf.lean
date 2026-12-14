import CodexAIGCKoszulIntersectionPresheaf
import CodexAIGCKoszulGlobalExponential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulIntersectionPresheaf

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {X : AnalyticManifold}

abbrev sectionsSheaf (D : SimpleNormalCrossingDivisor X) (q : ℕ) : ModuleSheaf ℚ X.space :=
  (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionMap D q)).obj
    (LocallyConstantModuleSheaf.sheaf ℚ (multipleIntersectionSpace D q))

private def homeoOverOpen (D : SimpleNormalCrossingDivisor X) (q : ℕ) (U : Opens X.space) :
    ((Opens.map (multipleIntersectionModel D q).map).obj U) ≃ₜ preimage D q U := by
  let A := multipleIntersectionModel D q
  let e := A.underlying
  have h (s : preimage D q U) : e.symm s.val ∈ (Opens.map A.map).obj U := by
    change multipleIntersectionMap D q (e (e.symm s.val)) ∈ U
    rw [e.apply_symm_apply]
    exact s.property
  exact {
    toFun := fun s => ⟨e s.val, s.property⟩
    invFun := fun s => ⟨e.symm s.val, h s⟩
    left_inv := fun s => Subtype.ext (e.symm_apply_apply s.val)
    right_inv := fun s => Subtype.ext (e.apply_symm_apply s.val)
    continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val)
      (fun s => s.property)
    continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) h
  }

set_option maxHeartbeats 800000 in
/-- The chosen analytic coproduct model and the actual labeled intersections
have the same direct-image constant sheaf under the model homeomorphism. -/
def modelSheafIso (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D q).map).obj
      (constantSheaf ℚ (multipleIntersectionModel D q).analytic.space) ≅ sectionsSheaf D q := by
  let A := multipleIntersectionModel D q
  let P := TopCat.Sheaf.pushforward (ModuleCat ℚ) A.map
  refine P.mapIso (LocallyConstantModuleSheaf.constantIso ℚ A.analytic.space) ≪≫
    ObjectProperty.isoMk _ ?_
  refine NatIso.ofComponents (fun U => (LocallyConstant.congrLeftₗ ℚ (homeoOverOpen D q U.unop)).toModuleIso) ?_
  intro U V j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro z
  rfl

#print axioms modelSheafIso

end CodexAIGC.KoszulIntersectionPresheaf

