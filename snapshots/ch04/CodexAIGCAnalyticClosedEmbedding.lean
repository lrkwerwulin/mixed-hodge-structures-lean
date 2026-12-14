import CodexAIGCAnalyticSectionContinuity

/-! A closed immersion of the original complex schemes induces a closed
embedding of their modeled analytic spaces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Topology

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace AnalyticClosedRange

open AnalyticAffineEvaluation

private theorem exists_target_open {A B : Scheme} (g : A ⟶ B) [IsClosedImmersion g]
    (U : A.Opens) : ∃ V : B.Opens, g ⁻¹ᵁ V = U := by
  let V : B.Opens := ⟨(g '' (U : Set A)ᶜ)ᶜ,
    (g.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, ?_⟩
  ext x
  change g x ∉ g '' (U : Set A)ᶜ ↔ x ∈ U
  constructor
  · intro hx
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  · intro hx
    rintro ⟨y, hy, h⟩
    exact hy (g.isClosedEmbedding.injective h ▸ hx)

private theorem continuous_inverse {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    [IsClosedImmersion f.algebraic] :
    Continuous (Equiv.ofInjective f.analyticMap (injective_of_isClosedImmersion f)).symm := by
  let E := Equiv.ofInjective f.analyticMap (injective_of_isClosedImmersion f)
  have he (y : Set.range f.analyticMap) : f.analyticMap (E.symm y) = y.val :=
    Equiv.apply_ofInjective_symm _ _
  apply continuous_iff_continuousAt.2
  intro y
  obtain ⟨C, _, hyC⟩ := X.affine_covers (E.symm y)
  letI : IsOpenImmersion C.embedding := C.openImmersion
  let U := C.embedding.opensRange
  have hxU : schemePoint X (E.symm y) ∈ U := (mem_chart_iff _ _).1 hyC
  obtain ⟨V, hV⟩ := exists_target_open f.algebraic U
  have hyV : schemePoint Y y.val ∈ V := by
    rw [← he y, schemePoint_natural]
    change schemePoint X (E.symm y) ∈ f.algebraic ⁻¹ᵁ V
    rwa [hV]
  obtain ⟨W, hW, hyW, hWV⟩ := exists_isAffineOpen_mem_and_subset hyV
  have hpre : f.algebraic ⁻¹ᵁ W ≤ U := by
    rw [← hV]
    exact fun _ h => hWV h
  let A : Set (Set.range f.analyticMap) := Subtype.val ⁻¹' (analyticOpen Y W : Set Y.analytic.space)
  have hA : IsOpen A := (analyticOpen Y W).isOpen.preimage continuous_subtype_val
  have hyA : y ∈ A := hyW
  have hcont : ContinuousOn E.symm A := by
    rw [continuousOn_iff_continuous_restrict]
    let β : A → analyticOpen Y W := fun t => ⟨t.val.val, t.property⟩
    have hβ : Continuous β := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hx (t : A) : schemePoint X (E.symm t.val) ∈ f.algebraic ⁻¹ᵁ W := by
      change f.algebraic (schemePoint X (E.symm t.val)) ∈ W
      rw [← schemePoint_natural, he]
      exact t.property
    have hC (t : A) : E.symm t.val ∈ C.domain :=
      (mem_chart_iff _ _).2 (hpre (hx t))
    let α : A → C.domain := fun t => ⟨E.symm t.val, hC t⟩
    have hα : Continuous α := C.euclideanTopology.continuous_iff.2 (by
      apply continuous_pi
      intro r
      obtain ⟨s, hs⟩ := exists_chart_section C r
      let s' := X.scheme.presheaf.map (homOfLE hpre).op s
      obtain ⟨a, ha⟩ := f.algebraic.app_surjective W hW s'
      apply ((continuous_evaluate Y W a).comp hβ).congr
      intro t
      change evaluate Y W a (β t) = C.evaluation (α t) r
      let x := E.symm t.val
      let p := (X.points x).val
      have hp := f.point_compatibility x
      change (Y.points (f.analyticMap (E.symm t.val))).val = p ≫ f.algebraic at hp
      rw [he t.val] at hp
      have heval := ConcreteCategory.congr_hom (evalOpen_natural f.algebraic p W (hx t)) a
      have hr := ConcreteCategory.congr_hom (evalOpen_restrict p hpre (hx t)) s
      have he' := ConcreteCategory.congr_hom (evalOpen_congr hp W t.property
        (by rw [Scheme.Hom.comp_apply]; exact hx t)) a
      calc
        _ = _ := he'.trans heval
        _ = evalOpen p U (hpre (hx t)) s := by rw [CommRingCat.comp_apply, ha]; exact hr
        _ = C.evaluation (α t) r := hs (α t))
    exact continuous_subtype_val.comp hα
  exact (hcont y hyA).continuousAt (hA.mem_nhds hyA)

theorem isClosedEmbedding {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    [IsClosedImmersion f.algebraic] : Topology.IsClosedEmbedding f.analyticMap := by
  let E := Equiv.ofInjective f.analyticMap (injective_of_isClosedImmersion f)
  let h : X.analytic.space ≃ₜ Set.range f.analyticMap :=
    { E with
      continuous_toFun := f.analyticMap.hom.continuous.subtype_mk _
      continuous_invFun := continuous_inverse f }
  refine ⟨Topology.IsEmbedding.subtypeVal.comp h.isEmbedding, ?_⟩
  exact isClosed_range f

end AnalyticClosedRange
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
