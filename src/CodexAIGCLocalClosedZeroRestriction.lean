import CodexAIGCLocalZeroLocallyConstantEquiv
import CodexAIGCLocalDeRhamPresheaf

/-! Actual restriction of closed zero forms and its locally constant
function dictionary. All compatibility comes from the actual differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
def locallyConstantRestriction {U V : Set E} (hUV : U ⊆ V) :
    LocallyConstant V ℝ →ₗ[ℝ] LocallyConstant U ℝ :=
  LocallyConstant.comapₗ ℝ
    ⟨fun x => ⟨x.val, hUV x.property⟩,
      continuous_subtype_val.subtype_mk (fun x => hUV x.property)⟩

theorem closedZeroExteriorDerivativeOn_formRestriction {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (n : ℕ)
    (q : FormOn E V n) :
    exteriorDerivativeOn hU.uniqueDiffOn n (formRestriction hUV n q) =
      formRestriction hUV (n+1) (exteriorDerivativeOn hV.uniqueDiffOn n q) := by
  have h := exteriorDerivativeOn_comp_pullbackOn hU hV.uniqueDiffOn
    id contDiffOn_id (fun _ hx => hUV hx) n
  rw [← formRestriction_eq_pullbackOn hU.uniqueDiffOn hUV n,
    ← formRestriction_eq_pullbackOn hU.uniqueDiffOn hUV (n+1)] at h
  exact congrArg (fun L => L q) h

def closedZeroRestriction {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    LinearMap.ker (exteriorDerivativeOn hV.uniqueDiffOn 0) →ₗ[ℝ]
      LinearMap.ker (exteriorDerivativeOn hU.uniqueDiffOn 0) :=
  ((formRestriction hUV 0).comp
    (LinearMap.ker (exteriorDerivativeOn hV.uniqueDiffOn 0)).subtype).codRestrict _ (by
      intro a
      change exteriorDerivativeOn hU.uniqueDiffOn 0 (formRestriction hUV 0 a.val) = 0
      rw [closedZeroExteriorDerivativeOn_formRestriction hU hV hUV 0, a.property, map_zero])

theorem closedZeroFormFunction_restriction {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (a : LinearMap.ker (exteriorDerivativeOn hV.uniqueDiffOn 0)) :
    closedZeroFormFunction hU (closedZeroRestriction hU hV hUV a) =
      locallyConstantRestriction hUV (closedZeroFormFunction hV a) := by
  apply LocallyConstant.ext
  intro x
  change (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm
      (evaluation 0 x.val x.property (formRestriction hUV 0 a.val)) =
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm
      (evaluation 0 x.val (hUV x.property) a.val)
  rw [evaluation_formRestriction]

theorem closedZeroRestriction_id {U : Set E} (hU : IsOpen U) :
    closedZeroRestriction hU hU (Set.Subset.refl U) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  change formRestriction (Set.Subset.refl U) 0 a.val = a.val
  rw [formRestriction_eq_pullbackOn hU.uniqueDiffOn, pullbackOn_id]
  rfl

theorem closedZeroRestriction_comp {U V W : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUV : U ⊆ V) (hVW : V ⊆ W) :
    (closedZeroRestriction hU hV hUV).comp (closedZeroRestriction hV hW hVW) =
      closedZeroRestriction hU hW (hUV.trans hVW) := by
  apply LinearMap.ext
  intro a
  apply (closedZeroFormFunction_injective hU)
  rw [LinearMap.comp_apply, closedZeroFormFunction_restriction,
    closedZeroFormFunction_restriction, closedZeroFormFunction_restriction]
  apply LocallyConstant.ext
  intro x
  rfl

end CodexAIGC.MixedHodge.LocalDifferentialForms
