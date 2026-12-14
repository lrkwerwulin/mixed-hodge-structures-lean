import CodexAIGCLocallyZeroContinuousSimplexDictionary
import CodexAIGCContinuousSingularTopOpenIso

/-! Actual continuous open restrictions vanish precisely on all supported
continuous singular simplices; open lifting gives the reverse implication. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

lemma openContinuousCochainPullback_generator (f : M → N) (hf : Continuous f)
    (n : ℕ) (φ : Module.Dual ℝ ((continuousNativeChains N).X n))
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) :
    ((openContinuousChainMap f hf).f n).hom.dualMap φ
      (simplexGenerator (continuousNativeSet M) n σ) =
      φ (simplexGenerator (continuousNativeSet N) n
        ((openContinuousSingularMap f hf).app _ σ)) :=
  congrArg φ (openContinuousChainMap_generator f hf n σ)

lemma continuousCochainOpenRestriction_zero_iff (U : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((continuousSingularChainComplex (M := M)).X n)) :
    ((openContinuousCochainPullback (Subtype.val : U → M)
      continuous_subtype_val).f n).hom φ = 0 ↔
      ∀ σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n)),
        (∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
          (op (SimplexCategory.mk n)) σ x ∈ U) →
        φ (simplexGenerator (continuousNativeSet M) n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    let τ := continuousSimplexOpenLift U σ hσ
    change ((openContinuousChainMap (Subtype.val : U → M)
      continuous_subtype_val).f n).hom.dualMap φ = 0 at hφ
    have hg := openContinuousCochainPullback_generator
      (Subtype.val : U → M) continuous_subtype_val n φ τ
    have hz := congrArg
      (fun ψ : Module.Dual ℝ ((continuousNativeChains U).X n) =>
        ψ (simplexGenerator (continuousNativeSet U) n τ)) hφ
    have he := continuousSimplexOpenLift_inclusion U σ hσ
    have hgen := congrArg (fun q => φ (simplexGenerator (continuousNativeSet M) n q)) he
    exact hgen.symm.trans (hg.symm.trans (by simpa only [LinearMap.zero_apply] using hz))
  · intro hφ
    change ((openContinuousChainMap (Subtype.val : U → M)
      continuous_subtype_val).f n).hom.dualMap φ = 0
    apply simplicialCochain_ext (continuousNativeSet U) n
    intro τ
    let σ := (openContinuousSingularMap (Subtype.val : U → M)
      continuous_subtype_val).app (op (SimplexCategory.mk n)) τ
    have hσ : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
        (op (SimplexCategory.mk n)) σ x ∈ U := by
      intro x
      change (TopCat.toSSetObjEquiv (TopCat.of U)
        (op (SimplexCategory.mk n)) τ x).val ∈ U
      exact (TopCat.toSSetObjEquiv (TopCat.of U)
        (op (SimplexCategory.mk n)) τ x).property
    exact (openContinuousCochainPullback_generator
      (Subtype.val : U → M) continuous_subtype_val n φ τ).trans (hφ σ hσ)

lemma locallyZeroContinuousCochain_iff_open_restrictions (n : ℕ)
    (φ : Module.Dual ℝ ((continuousSingularChainComplex (M := M)).X n)) :
    IsLocallyZeroContinuousCochain n φ ↔
      ∀ p : M, ∃ U : Opens M, p ∈ U ∧
        ((openContinuousCochainPullback (Subtype.val : U → M)
          continuous_subtype_val).f n).hom φ = 0 := by
  rw [locallyZeroContinuousCochain_iff_simplex_neighborhoods]
  constructor
  · intro hp p
    obtain ⟨U,hpU,hU⟩ := hp p
    exact ⟨U,hpU,(continuousCochainOpenRestriction_zero_iff U n φ).mpr hU⟩
  · intro hp p
    obtain ⟨U,hpU,hU⟩ := hp p
    exact ⟨U,hpU,(continuousCochainOpenRestriction_zero_iff U n φ).mp hU⟩

end CodexAIGC.MixedHodge.ContinuousSingular
