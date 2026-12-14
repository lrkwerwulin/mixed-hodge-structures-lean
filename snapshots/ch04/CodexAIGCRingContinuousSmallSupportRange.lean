import CodexAIGCSmallSmoothSingularSupportRange
import CodexAIGCCoefficientSmallContinuousDegreeSplitting
import CodexAIGCRingContinuousSubdivisionComponents
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open NativeSimplicialChainSupport
open ContinuousSingular RingAffineVertexChains
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

def smallChainSupport (n : ℕ) :
    Submodule R ((continuousSingularChainComplex R (M := M)).X n) :=
  chainSupport R (TopCat.toSSet.obj (TopCat.of M)) n
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}

lemma smallChainSupport_eq_range (n : ℕ) :
    smallChainSupport R (M := M) U n =
      LinearMap.range ((coefficientSmallContinuousInclusion R (M := M) U).f n).hom := by
  rw [coefficientSmallContinuousInclusion, chainMap_range_eq_support_range]
  unfold smallChainSupport
  congr 1
  ext σ
  constructor
  · intro hσ
    exact ⟨⟨σ,hσ⟩,rfl⟩
  · rintro ⟨τ,rfl⟩
    exact τ.2

end CodexAIGC.MixedHodge.RingContinuousSingular




