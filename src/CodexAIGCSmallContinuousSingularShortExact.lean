import CodexAIGCSmallContinuousSingularChains
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! Degreewise free coproduct retractions give genuine monomorphisms for
the small-chain inclusion. Only the generic final lemma assumes acyclicity
of the relative complex; no geometric acyclicity is asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

def smallChainTermRetraction (n : ℕ) :
    (continuousSingularChainComplex (M := M)).X n ⟶
      (smallContinuousSingularChainComplex (M := M) U).X n := by
  classical
  exact ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan
    (ModuleCat.of ℝ ℝ) n).desc (Cofan.mk _ (fun σ =>
      if h :IsCoverSmall U _ σ then
        (smallContinuousSingularSet (M := M) U).ιChainComplex ⟨σ,h⟩ else 0))

lemma smallChainTermRetraction_fac (n : ℕ) :
    (smallContinuousSingularChainInclusion (M := M) U).f n ≫
      smallChainTermRetraction U n = 𝟙 _ := by
  classical
  dsimp only [smallContinuousSingularChainComplex, continuousSingularChainComplex]
  apply SSet.chainComplex_hom_ext
  intro σ
  rcases σ with ⟨σ, hσ⟩
  rw [← Category.assoc, smallContinuousSingularChainInclusion_generator]
  rw [Category.comp_id]
  dsimp only [smallChainTermRetraction]
  have hf := ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan
    (ModuleCat.of ℝ ℝ) n).fac (Cofan.mk _ (fun τ =>
      if h :IsCoverSmall U _ τ then
        (smallContinuousSingularSet (M := M) U).ιChainComplex ⟨τ,h⟩ else 0)) ⟨σ⟩
  simpa only [SSet.chainComplexXCofan, Cofan.mk_ι_app, dif_pos hσ,
    Category.comp_id] using hf

instance smallContinuousSingularChainInclusion_term_mono (n : ℕ) :
    Mono ((smallContinuousSingularChainInclusion (M := M) U).f n) :=
  mono_of_mono_fac (smallChainTermRetraction_fac U n)

instance smallContinuousSingularChainInclusion_mono :
    Mono (smallContinuousSingularChainInclusion (M := M) U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  infer_instance

def smallContinuousSingularShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{0} ℝ) ℕ) :=
  ShortComplex.cokernelSequence (smallContinuousSingularChainInclusion (M := M) U)

lemma smallContinuousSingularShortComplex_shortExact :
    (smallContinuousSingularShortComplex (M := M) U).ShortExact := by
  change (ShortComplex.cokernelSequence
    (smallContinuousSingularChainInclusion (M := M) U)).ShortExact
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (by change Mono (smallContinuousSingularChainInclusion (M := M) U); infer_instance)
    (by change Epi (cokernel.π (smallContinuousSingularChainInclusion (M := M) U)); infer_instance)

end CodexAIGC.MixedHodge.ContinuousSingular




