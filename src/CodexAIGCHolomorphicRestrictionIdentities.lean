import CodexAIGCPetersSteenbrinkCh04HolomorphicFunctions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicRestrictionIdentities
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

theorem zero_restrict (X : AnalyticManifold) {V W : Opens X.space}
    (h : W ≤ V) (a : HolomorphicForm X V 0) :
    formZeroToFunction X W (formRestrict X h 0 a) =
      functionRestrict X h (formZeroToFunction X V a) := by
  apply Subtype.ext
  funext x
  let e := selectedAtlasChart X x.val
  let z := e.val x.val
  have hx : x.val ∈ e.val.source := (Classical.choose_spec (X.covers x.val)).2
  have hz : z ∈ chartDomain X W e := by
    refine ⟨e.val.map_source hx,?_⟩
    change e.val.symm (e.val x.val) ∈ interior (W : Set X.space)
    rw [e.val.left_inv hx,W.isOpen.interior_eq]
    exact x.property
  change (if z ∈ chartDomain X W e then a.val e z else 0)
    (fun i : Fin 0 => Fin.elim0 i) = a.val e z (fun i : Fin 0 => Fin.elim0 i)
  rw [if_pos hz]

theorem zero_symm_restrict (X : AnalyticManifold) {V W : Opens X.space}
    (h : W ≤ V) (f : HolomorphicFunction X V) :
    formRestrict X h 0 ((holomorphicFunctionEquiv X V).symm f) =
      (holomorphicFunctionEquiv X W).symm (functionRestrict X h f) := by
  apply (holomorphicFunctionEquiv X W).injective
  have he := zero_restrict X h ((holomorphicFunctionEquiv X V).symm f)
  change (holomorphicFunctionEquiv X W) (formRestrict X h 0 ((holomorphicFunctionEquiv X V).symm f)) =
    functionRestrict X h ((holomorphicFunctionEquiv X V) ((holomorphicFunctionEquiv X V).symm f)) at he
  rw [LinearEquiv.apply_symm_apply] at he
  rw [LinearEquiv.apply_symm_apply]
  exact he

theorem derivative_restrict (X : AnalyticManifold) {V W : Opens X.space}
    (h : W ≤ V) (f : HolomorphicFunction X V) :
    formRestrict X h 1 (holomorphicFunctionDerivative X V f) =
      holomorphicFunctionDerivative X W (functionRestrict X h f) := by
  have hd := LinearMap.congr_fun (formDerivative_restrict X h 0)
    ((holomorphicFunctionEquiv X V).symm f)
  change formDerivative X W 0 (formRestrict X h 0 ((holomorphicFunctionEquiv X V).symm f)) =
    formRestrict X h 1 (holomorphicFunctionDerivative X V f) at hd
  exact hd.symm.trans (congrArg (formDerivative X W 0) (zero_symm_restrict X h f))

theorem coefficient_restrict (X : AnalyticManifold) {V W : Opens X.space}
    (h : W ≤ V) (p : ℕ) (f : HolomorphicFunction X V) (a : HolomorphicForm X V p) :
    formRestrict X h p (coefficientFormMultiply X V p f a) =
      coefficientFormMultiply X W p (functionRestrict X h f) (formRestrict X h p a) := by
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X W e then (coefficientFormMultiply X V p f a).val e z else 0) =
    (coefficientFormMultiply X W p (functionRestrict X h f) (formRestrict X h p a)).val e z
  by_cases hz : z ∈ chartDomain X W e
  · have hv : z ∈ chartDomain X V e := ⟨hz.1,interior_mono h hz.2⟩
    rw [if_pos hz]
    simp only [coefficientFormMultiply,dif_pos hz,dif_pos hv]
    change f.val ⟨e.val.symm z,interior_subset hv.2⟩ • a.val e z =
      (functionRestrict X h f).val ⟨e.val.symm z,interior_subset hz.2⟩ •
        (if z ∈ chartDomain X W e then a.val e z else 0)
    rw [if_pos hz]
    rfl
  · rw [if_neg hz]
    simp only [coefficientFormMultiply,dif_neg hz]

end CodexAIGC.HolomorphicRestrictionIdentities
