import CodexAIGCSmallSmoothSingularRelativeComplex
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
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

def smallChainTermRetraction (n : ℕ) :
    (smoothSingularChainComplex (M := M) I).X n ⟶
      (smallSmoothSingularChainComplex (M := M) I U).X n := by
  classical
  exact ((smoothSingularSet (M := M) I).isColimitChainComplexXCofan
    (ModuleCat.of ℝ ℝ) n).desc (Cofan.mk _ (fun σ =>
      if h : IsCoverSmall I U _ σ then
        (smallSmoothSingularSet (M := M) I U).ιChainComplex ⟨σ,h⟩ else 0))

lemma smallChainTermRetraction_fac (n : ℕ) :
    (smallSmoothSingularChainInclusion (M := M) I U).f n ≫
      smallChainTermRetraction I U n = 𝟙 _ := by
  classical
  dsimp only [smallSmoothSingularChainComplex, smoothSingularChainComplex]
  apply SSet.chainComplex_hom_ext
  intro σ
  rcases σ with ⟨σ, hσ⟩
  rw [← Category.assoc, smallSmoothSingularChainInclusion_generator]
  rw [Category.comp_id]
  dsimp only [smallChainTermRetraction]
  have hf := ((smoothSingularSet (M := M) I).isColimitChainComplexXCofan
    (ModuleCat.of ℝ ℝ) n).fac (Cofan.mk _ (fun τ =>
      if h : IsCoverSmall I U _ τ then
        (smallSmoothSingularSet (M := M) I U).ιChainComplex ⟨τ,h⟩ else 0)) ⟨σ⟩
  simpa only [SSet.chainComplexXCofan, Cofan.mk_ι_app, dif_pos hσ,
    Category.comp_id] using hf

instance smallSmoothSingularChainInclusion_term_mono (n : ℕ) :
    Mono ((smallSmoothSingularChainInclusion (M := M) I U).f n) :=
  mono_of_mono_fac (smallChainTermRetraction_fac I U n)

instance smallSmoothSingularChainInclusion_mono :
    Mono (smallSmoothSingularChainInclusion (M := M) I U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  infer_instance

def smallSmoothSingularShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{0} ℝ) ℕ) :=
  ShortComplex.cokernelSequence (smallSmoothSingularChainInclusion (M := M) I U)

lemma smallSmoothSingularShortComplex_shortExact :
    (smallSmoothSingularShortComplex (M := M) I U).ShortExact := by
  change (ShortComplex.cokernelSequence
    (smallSmoothSingularChainInclusion (M := M) I U)).ShortExact
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (by change Mono (smallSmoothSingularChainInclusion (M := M) I U); infer_instance)
    (by change Epi (cokernel.π (smallSmoothSingularChainInclusion (M := M) I U)); infer_instance)

end CodexAIGC.MixedHodge.SmoothSingular

