import CodexAIGCSmoothSingularSimplexOpenLift

/-! Actual smooth simplices supported in an open set lift to its native
smooth singular set, and forgetting the lift recovers the original simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothSimplexOpenLift {n : ℕ} (U : Opens M)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
      (op (SimplexCategory.mk n)) σ.1 x ∈ U) :
    (smoothSingularSet (M := U) I).obj (op (SimplexCategory.mk n)) := by
  let s := Classical.choose σ.2
  have hs : s.singularSimplex I = σ.1 := Classical.choose_spec σ.2
  have hU : ∀ x, s.continuousSimplex I x ∈ U := by
    intro x
    rw [← s.singularSimplex_continuous I, hs]
    exact h x
  exact (s.openLift U hU).smoothSimplex

lemma smoothSimplexOpenLift_inclusion {n : ℕ} (U : Opens M)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
      (op (SimplexCategory.mk n)) σ.1 x ∈ U) :
    (smoothSingularMap I I (Subtype.val : U → M) contMDiff_subtype_val).app
      (op (SimplexCategory.mk n)) (smoothSimplexOpenLift I U σ h) = σ := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n))).injective
  ext x
  change (Classical.choose σ.2).continuousSimplex I x = _
  rw [← (Classical.choose σ.2).singularSimplex_continuous I,
    Classical.choose_spec σ.2]

end CodexAIGC.MixedHodge.SmoothSingular
