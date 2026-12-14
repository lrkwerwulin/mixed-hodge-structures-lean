import CodexAIGCLocallyZeroSmoothSimplexDictionary
import CodexAIGCSmoothSingularSimplexOpenLiftDictionary
import CodexAIGCSmoothSingularTopOpenIso

/-! Genuine open restriction vanishing is equivalent to vanishing on
supported smooth simplices. Actual open lifting proves the reverse
dictionary, and the native top-open isomorphism obeys restriction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma smoothCochainOpenRestriction_zero_iff (U : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n)) :
    ((smoothSingularCochainPullback I I (Subtype.val : U → M)
      contMDiff_subtype_val).f n).hom φ = 0 ↔
      ∀ σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)),
        (∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
          (op (SimplexCategory.mk n)) σ.1 x ∈ U) →
        φ (simplexGenerator (smoothSingularSet I) n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    let τ := smoothSimplexOpenLift I U σ hσ
    change ((smoothSingularChainMap I I (Subtype.val : U → M)
      contMDiff_subtype_val).f n).hom.dualMap φ = 0 at hφ
    have hg := smoothSingularCochainPullback_generator I I
      (Subtype.val : U → M) contMDiff_subtype_val n φ τ
    have hz := congrArg
      (fun ψ : Module.Dual ℝ ((smoothSingularChainComplex (M := U) I).X n) =>
        ψ (simplexGenerator (smoothSingularSet I) n τ)) hφ
    have he := smoothSimplexOpenLift_inclusion I U σ hσ
    have hgen := congrArg (fun q => φ (simplexGenerator (smoothSingularSet I) n q)) he
    exact hgen.symm.trans (hg.symm.trans (by simpa only [LinearMap.zero_apply] using hz))
  · intro hφ
    change ((smoothSingularChainMap I I (Subtype.val : U → M)
      contMDiff_subtype_val).f n).hom.dualMap φ = 0
    apply simplicialCochain_ext (smoothSingularSet (M := U) I) n
    intro τ
    let σ := (smoothSingularMap I I (Subtype.val : U → M)
      contMDiff_subtype_val).app (op (SimplexCategory.mk n)) τ
    have hσ : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
        (op (SimplexCategory.mk n)) σ.1 x ∈ U := by
      intro x
      change (TopCat.toSSetObjEquiv (TopCat.of U)
        (op (SimplexCategory.mk n)) τ.1 x).val ∈ U
      exact (TopCat.toSSetObjEquiv (TopCat.of U)
        (op (SimplexCategory.mk n)) τ.1 x).property
    exact (smoothSingularCochainPullback_generator I I
      (Subtype.val : U → M) contMDiff_subtype_val n φ τ).trans (hφ σ hσ)

lemma locallyZeroSmoothCochain_iff_open_restrictions (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n)) :
    IsLocallyZeroSmoothCochain I n φ ↔
      ∀ p : M, ∃ U : Opens M, p ∈ U ∧
        ((smoothSingularCochainPullback I I (Subtype.val : U → M)
          contMDiff_subtype_val).f n).hom φ = 0 := by
  rw [locallyZeroSmoothCochain_iff_simplex_neighborhoods]
  constructor
  · intro hp p
    obtain ⟨U,hpU,hU⟩ := hp p
    exact ⟨U,hpU,(smoothCochainOpenRestriction_zero_iff I U n φ).mpr hU⟩
  · intro hp p
    obtain ⟨U,hpU,hU⟩ := hp p
    exact ⟨U,hpU,(smoothCochainOpenRestriction_zero_iff I U n φ).mp hU⟩

lemma smoothSingularTopOpenCochainIso_restriction (U : Opens M) :
    (smoothSingularTopOpenCochainIso (M := M) I).hom ≫
      smoothSingularCochainPullback I I (Opens.inclusion (show U ≤ ⊤ from le_top))
        (contMDiff_inclusion le_top) =
      smoothSingularCochainPullback I I (Subtype.val : U → M)
        contMDiff_subtype_val := by
  change smoothSingularCochainPullback I I (Subtype.val : (⊤ : Opens M) → M)
    contMDiff_subtype_val ≫ _ = _
  rw [←smoothSingularCochainPullback_comp]
  rfl

end CodexAIGC.MixedHodge.SmoothSingular