import CodexAIGCSmoothSingularHomotopy
import CodexAIGCNativeChainDualHomotopy
import CodexAIGCSmoothSingularMapCochains

/-! The already proved native smooth simplicial homotopy gives the
actual dual cochain homotopy and equality of the induced cohomology maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)

def smoothSingularRealParameterCochainHomotopy (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (f g : M → N) (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hzero : ∀ x, h (x,0) = f x) (hone : ∀ x, h (x,1) = g x) :
    Homotopy (smoothSingularCochainPullback I J f hf)
      (smoothSingularCochainPullback I J g hg) :=
  dualChainHomotopy (smoothSingularChainHomotopy I J h hh f g hf hg hzero hone)

lemma smoothSingularRealParameterCochainHomotopy_homologyMap_eq (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (f g : M → N) (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hzero : ∀ x, h (x,0) = f x) (hone : ∀ x, h (x,1) = g x) (n : ℕ) :
    homologyMap (smoothSingularCochainPullback I J f hf) n =
      homologyMap (smoothSingularCochainPullback I J g hg) n :=
  (smoothSingularRealParameterCochainHomotopy I J h hh f g hf hg hzero hone).homologyMap_eq n

end CodexAIGC.MixedHodge.SmoothSingular
