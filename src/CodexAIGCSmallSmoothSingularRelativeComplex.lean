import CodexAIGCSmallSmoothSingularChains
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! The actual categorical cokernel of the cover-small chain inclusion.
This relative complex is defined without an acyclicity or small-chain
quasi-isomorphism premise. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

def smallSmoothSingularRelativeComplex : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  cokernel (smallSmoothSingularChainInclusion (M := M) I U)

def smallSmoothSingularRelativeProjection :
    smoothSingularChainComplex (M := M) I ⟶
      smallSmoothSingularRelativeComplex (M := M) I U :=
  cokernel.π (smallSmoothSingularChainInclusion (M := M) I U)

lemma smallSmoothSingularRelativeProjection_comp :
    smallSmoothSingularChainInclusion (M := M) I U ≫
      smallSmoothSingularRelativeProjection (M := M) I U = 0 :=
  cokernel.condition _

def smallSmoothSingularRelativeDesc
    {D : ChainComplex (ModuleCat.{0} ℝ) ℕ}
    (f : smoothSingularChainComplex (M := M) I ⟶ D)
    (hf : smallSmoothSingularChainInclusion (M := M) I U ≫ f = 0) :
    smallSmoothSingularRelativeComplex (M := M) I U ⟶ D :=
  cokernel.desc (smallSmoothSingularChainInclusion (M := M) I U) f hf

lemma smallSmoothSingularRelativeDesc_fac
    {D : ChainComplex (ModuleCat.{0} ℝ) ℕ}
    (f : smoothSingularChainComplex (M := M) I ⟶ D)
    (hf : smallSmoothSingularChainInclusion (M := M) I U ≫ f = 0) :
    smallSmoothSingularRelativeProjection (M := M) I U ≫
      smallSmoothSingularRelativeDesc I U f hf = f :=
  cokernel.π_desc _ _ _

end CodexAIGC.MixedHodge.SmoothSingular
