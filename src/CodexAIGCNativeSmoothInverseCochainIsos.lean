import CodexAIGCNativeDeRhamPullbackFunctoriality
import CodexAIGCSmoothSingularMapCochains

/-! Actual smooth inverse maps induce inverse native cochain maps.
The given data are smooth maps and pointwise inverse equations. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless]

def smoothInverseDeRhamIso (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → M) (hg : ContMDiff J I ∞ g)
    (hgf : g ∘ f = id) (hfg : f ∘ g = id) :
    manifoldDeRhamComplex (M := N) J ≅ manifoldDeRhamComplex (M := M) I where
  hom := manifoldDeRhamPullback I J f hf
  inv := manifoldDeRhamPullback J I g hg
  hom_inv_id := by
    rw [←manifoldDeRhamPullback_comp J I J g hg f hf]
    simpa only [hfg] using manifoldDeRhamPullback_id J
  inv_hom_id := by
    rw [←manifoldDeRhamPullback_comp I J I f hf g hg]
    simpa only [hgf] using manifoldDeRhamPullback_id I

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless] in
def smoothInverseSingularCochainIso (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → M) (hg : ContMDiff J I ∞ g)
    (hgf : g ∘ f = id) (hfg : f ∘ g = id) :
    smoothSingularCochainComplex (M := N) J ≅ smoothSingularCochainComplex (M := M) I where
  hom := smoothSingularCochainPullback I J f hf
  inv := smoothSingularCochainPullback J I g hg
  hom_inv_id := by
    rw [←smoothSingularCochainPullback_comp J I J g hg f hf]
    simpa only [hfg] using smoothSingularCochainPullback_id J
  inv_hom_id := by
    rw [←smoothSingularCochainPullback_comp I J I f hf g hg]
    simpa only [hgf] using smoothSingularCochainPullback_id I

end CodexAIGC.MixedHodge.SmoothSingular
