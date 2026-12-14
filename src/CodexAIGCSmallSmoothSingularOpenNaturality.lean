import CodexAIGCSmallSmoothSingularOpenIso

/-! Actual open inclusions preserve support smallness for the restricted
cover. Their square with the canonical small simplex inclusion commutes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
  {J : Type} (U : J → Opens M) {W V : Opens M} (hWV : W ≤ V)

def smallSmoothSingularOpenMap :
    smallSmoothSingularSet (M := W) I (coverOn U W) ⟶
      smallSmoothSingularSet (M := V) I (coverOn U V) where
  app a := ↾fun σ => ⟨(smoothSingularMap I I (Opens.inclusion hWV)
    (contMDiff_inclusion hWV)).app a σ.1, by
      obtain ⟨j,hj⟩ := σ.2
      exact ⟨j,fun x => hj x⟩⟩
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((smoothSingularMap I I (Opens.inclusion hWV)
        (contMDiff_inclusion hWV)).naturality f) σ.1

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma smallSmoothSingularOpenMap_inclusion :
    smallSmoothSingularOpenMap I U hWV ≫ smallSmoothSingularInclusion I (coverOn U V) =
      smallSmoothSingularInclusion I (coverOn U W) ≫
        smoothSingularMap I I (Opens.inclusion hWV) (contMDiff_inclusion hWV) := rfl

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma smallSmoothSingularOpenIso_naturality
    (j : J) (hV : V ≤ U j) :
    smallSmoothSingularOpenMap I U hWV ≫ (smallSmoothSingularOpenIso I U V j hV).hom =
      (smallSmoothSingularOpenIso I U W j (hWV.trans hV)).hom ≫
        smoothSingularMap I I (Opens.inclusion hWV) (contMDiff_inclusion hWV) := rfl

end CodexAIGC.MixedHodge.SmoothSingular

