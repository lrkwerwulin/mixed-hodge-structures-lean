import CodexAIGCManifoldOpenLocalPoincare
import CodexAIGCManifoldComplexDeRhamZeroCohomology
import CodexAIGCManifoldComplexPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.ComplexOpenPoincare
open CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

theorem locally_exact (U : Opens M) (x : M) (hx : x ∈ U) (n : ℕ)
    (a : SmoothComplexForm (M := U) I (n+1))
    (ha : complexExteriorDerivative I a = 0) :
    ∃ (V : Opens M) (_hxV : x ∈ V) (hVU : V ≤ U)
      (b : SmoothComplexForm (M := V) I n),
      complexExteriorDerivative I b =
        complexPullback I I (Opens.inclusion hVU) (contMDiff_inclusion hVU) a := by
  have hc := congrArg (fun c => complexFormParts I (n+2) c) ha
  rw [complexExteriorDerivative_parts, map_zero] at hc
  have hr : exteriorDerivative I (complexFormParts I (n+1) a).1 = 0 := congrArg Prod.fst hc
  have hi : exteriorDerivative I (complexFormParts I (n+1) a).2 = 0 := congrArg Prod.snd hc
  obtain ⟨V,hxV,hVU,br,hbr⟩ := manifoldOpenClosedForm_locally_exact I U x hx n _ hr
  obtain ⟨W,hxW,hWU,bi,hbi⟩ := manifoldOpenClosedForm_locally_exact I U x hx n _ hi
  let O : Opens M := V ⊓ W
  have hOV : O ≤ V := inf_le_left
  have hOW : O ≤ W := inf_le_right
  have hOU : O ≤ U := hOV.trans hVU
  let b : SmoothComplexForm (M := O) I n := complexFormFromParts I n
    (openFormRestriction I hOV n br, openFormRestriction I hOW n bi)
  refine ⟨O,⟨hxV,hxW⟩,hOU,b,?_⟩
  apply (complexFormPartsEquiv I (n+1)).injective
  change complexFormParts I (n+1) (complexExteriorDerivative I b) =
    complexFormParts I (n+1)
      (complexPullback I I (Opens.inclusion hOU) (contMDiff_inclusion hOU) a)
  rw [complexExteriorDerivative_parts,complexPullback_parts]
  simp only [b,complexFormParts_fromParts]
  apply Prod.ext
  · change exteriorDerivative I (openFormRestriction I hOV n br) =
      openFormRestriction I hOU (n+1) (complexFormParts I (n+1) a).1
    rw [exteriorDerivative_openFormRestriction,hbr,openFormRestriction_comp]
  · change exteriorDerivative I (openFormRestriction I hOW n bi) =
      openFormRestriction I hOU (n+1) (complexFormParts I (n+1) a).2
    rw [exteriorDerivative_openFormRestriction,hbi,openFormRestriction_comp]

end CodexAIGC.ComplexOpenPoincare
