import CodexAIGCSmallSmoothSingularSupportRange
import CodexAIGCSmallContinuousSingularChains
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSimplicialChainSupport
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

def smallChainSupport (n : ℕ) :
    Submodule ℝ ((continuousSingularChainComplex (M := M)).X n) :=
  chainSupport ℝ (TopCat.toSSet.obj (TopCat.of M)) n
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}

lemma smallChainSupport_eq_range (n : ℕ) :
    smallChainSupport (M := M) U n =
      LinearMap.range ((smallContinuousSingularChainInclusion (M := M) U).f n).hom := by
  rw [smallContinuousSingularChainInclusion, chainMap_range_eq_support_range]
  unfold smallChainSupport
  congr 1
  ext σ
  constructor
  · intro hσ
    exact ⟨⟨σ,hσ⟩,rfl⟩
  · rintro ⟨τ,rfl⟩
    exact τ.2

end CodexAIGC.MixedHodge.ContinuousSingular



