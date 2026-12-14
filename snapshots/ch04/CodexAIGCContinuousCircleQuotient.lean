import CodexAIGCContinuousFunctionsModule
import CodexAIGCNormalCircleCovering
import CodexAIGCNativeGodementResolutionExactness
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.ContinuousCircleQuotient

open CategoryTheory TopologicalSpace Topology Opposite Set MixedHodge.NativeModuleSheaves

/-- The same unit-period quotient that defines the positive normal cover. -/
def quotient : ContinuousAddMonoidHom ℝ (AddCircle (1 : ℝ)) where
  toFun x := (x : AddCircle (1 : ℝ))
  map_zero' := AddCircle.coe_zero (1 : ℝ)
  map_add' := AddCircle.coe_add (1 : ℝ)
  continuous_toFun := (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous

/-- A section of the circle has a real lift around every point of its domain,
using the local inverse of the genuine quotient covering. -/
theorem locally_lift {X : TopCat} (U : Opens X) (t : C(U, AddCircle (1 : ℝ)))
    (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      ∃ b : C(V, ℝ), ∀ z : V, quotient (b z) = t ⟨z.val, h z.property⟩ := by
  let f : ℝ → AddCircle (1 : ℝ) := (↑)
  let hf : IsLocalHomeomorph f := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (t ⟨x, hx⟩)
  let e := hf.localInverseAt a
  let W : Set U := t ⁻¹' e.source
  have hW : IsOpen W := t.continuous.isOpen_preimage _ e.open_source
  let V : Opens X := ⟨Subtype.val '' W, U.isOpen.isOpenMap_subtype_val _ hW⟩
  have hVU : V ≤ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hxV : x ∈ V := by
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change t ⟨x, hx⟩ ∈ e.source
    rw [← ha]
    exact hf.apply_self_mem_localInverseAt_source
  let i : C(V, U) := ((Opens.toTopCat X).map (homOfLE hVU)).hom
  let T := t.comp i
  have hT (z : V) : T z ∈ e.source := by
    obtain ⟨w, hw, he⟩ := z.property
    have hi : w = i z := Subtype.ext he
    change t w ∈ e.source at hw
    change t (i z) ∈ e.source
    exact (congrArg (fun r : U => t r ∈ e.source) hi).mp hw
  let P : C(V, e.source) := ⟨fun z => ⟨T z, hT z⟩, T.continuous.subtype_mk _⟩
  let b : C(V, ℝ) := ⟨fun z => e (T z),
    (continuousOn_iff_continuous_restrict.mp e.continuousOn_toFun).comp P.continuous⟩
  refine ⟨V, hVU, hxV, b, fun z => ?_⟩
  change f (e (T z)) = T z
  exact hf.apply_localInverseAt_of_mem (hT z)

/-- Real-valued continuous functions surject locally onto circle-valued
continuous functions, in the category of sheaves of integer modules. -/
theorem epi (X : TopCat) : Epi (ContinuousFunctionsModule.map X quotient) := by
  letI : Balanced (TopCat.Sheaf (ModuleCat ℤ) X) := inferInstanceAs (Balanced (ModuleSheaf ℤ X))
  let p := ContinuousFunctionsModule.map X quotient
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi p).1
  apply (TopCat.Presheaf.isLocallySurjective_iff p.hom).2
  intro U t x hx
  obtain ⟨V, hVU, hxV, b, hb⟩ := locally_lift U t x hx
  refine ⟨V, hVU, ⟨b, ?_⟩, hxV⟩
  exact ContinuousMap.ext hb

#print axioms locally_lift
#print axioms epi

end CodexAIGC.ContinuousCircleQuotient

