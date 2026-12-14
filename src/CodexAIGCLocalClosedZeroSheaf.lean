import CodexAIGCLocalClosedZeroPresheaf
import CodexAIGCLocalDifferentialFormSheaf

/-! Actual closed zero forms satisfy native sheaf gluing. Transport by the
proved presheaf isomorphism realizes the locally constant real sheaf. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closedZeroPresheaf_isSheaf : (closedZeroPresheaf (E := E)).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hcompat
  have hc : ∀ i j,
      formRestriction (Set.inter_subset_left : (U i : Set E) ∩ U j ⊆ U i) 0 (sf i).val =
      formRestriction (Set.inter_subset_right : (U i : Set E) ∩ U j ⊆ U j) 0 (sf j).val := by
    intro i j
    exact congrArg Subtype.val (hcompat i j)
  obtain ⟨q, hq, hunique⟩ := existsUnique_formOn_gluing
    (fun i => (U i : Set E)) (fun i => (U i).isOpen) (Opens.coe_iSup U) 0
    (fun i => (sf i).val) hc
  have hclosed : exteriorDerivativeOn (iSup U).isOpen.uniqueDiffOn 0 q = 0 := by
    apply formOn_ext
    intro x hx
    have hx' := hx
    rw [Opens.coe_iSup, Set.mem_iUnion] at hx'
    obtain ⟨i, hxi⟩ := hx'
    have hi : formRestriction
        (cover_subset (fun i => (U i : Set E)) (Opens.coe_iSup U) i) 1
        (exteriorDerivativeOn (iSup U).isOpen.uniqueDiffOn 0 q) = 0 := by
      rw [← closedZeroExteriorDerivativeOn_formRestriction (U i).isOpen (iSup U).isOpen,
        hq i]
      exact (sf i).property
    have he := congrArg (evaluation 1 x hxi) hi
    rw [evaluation_formRestriction] at he
    change evaluation 1 x hx (exteriorDerivativeOn (iSup U).isOpen.uniqueDiffOn 0 q) = 0
    change evaluation 1 x hx (exteriorDerivativeOn (iSup U).isOpen.uniqueDiffOn 0 q) = 0 at he
    exact he
  refine ⟨⟨q, hclosed⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    exact hq i
  · intro a ha
    apply Subtype.ext
    exact hunique a.val (fun i => congrArg Subtype.val (ha i))

theorem locallyConstantRealPresheaf_isSheaf :
    (locallyConstantRealPresheaf (E := E)).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (closedZeroLocallyConstantPresheafIso (E := E))
    closedZeroPresheaf_isSheaf

def closedZeroSheaf : TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of E) :=
  ⟨closedZeroPresheaf, closedZeroPresheaf_isSheaf⟩

def locallyConstantRealSheaf : TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of E) :=
  ⟨locallyConstantRealPresheaf, locallyConstantRealPresheaf_isSheaf⟩

end CodexAIGC.MixedHodge.LocalDifferentialForms
