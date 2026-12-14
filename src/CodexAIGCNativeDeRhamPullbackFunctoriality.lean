import CodexAIGCManifoldDeRhamPullback

/-! Identity and composition for the actual native de Rham cochain maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

theorem manifoldDeRhamPullback_id :
    manifoldDeRhamPullback (M := M) I I id contMDiff_id =
      𝟙 (manifoldDeRhamComplex I) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact pullback_id I α

section Composition
variable {F G N P Q T : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace Q] [TopologicalSpace T] [ChartedSpace Q T]
  (J : ModelWithCorners ℝ F G) (K : ModelWithCorners ℝ P Q)
  [IsManifold J ∞ N] [IsManifold K ∞ T] [J.Boundaryless] [K.Boundaryless]

theorem manifoldDeRhamPullback_comp (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → T) (hg : ContMDiff J K ∞ g) :
    manifoldDeRhamPullback I K (g ∘ f) (hg.comp hf) =
      manifoldDeRhamPullback J K g hg ≫ manifoldDeRhamPullback I J f hf := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact pullback_comp I J K f hf g hg α

end Composition
end CodexAIGC.MixedHodge.ManifoldDifferentialForms
