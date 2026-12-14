import CodexAIGCSmoothSingularLabelledLocalCochain

/-! The actual labelled local cochain evaluates on a supported simplex
as its chosen local cochain on the genuine open lift. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
  (U V : J → Opens M) (hcover : ∀ x : M, ∃ j, x ∈ V j)

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma labelledLocalCochain_generator (n : ℕ) (a : localCochainFamily I U n)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (hs : localSimplexSupport I U n (firstVertexLabel I V hcover n σ) σ) :
    labelledLocalCochain I U V hcover n a
        (simplexGenerator (smoothSingularSet (M := M) I) n σ) =
      a (firstVertexLabel I V hcover n σ)
        (simplexGenerator (smoothSingularSet (M := U (firstVertexLabel I V hcover n σ)) I)
          n (smoothSimplexOpenLift I (U (firstVertexLabel I V hcover n σ)) σ hs)) := by
  classical
  simp only [labelledLocalCochain, labelledSimplexCochain,
    simplexCochainLinear_generator, labelledSimplexEvaluation]
  rw [dif_pos hs]
  rfl

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma smoothSingularOpenInclusion_injective (A : Opens M) (n : ℕ) :
    Function.Injective
      ((smoothSingularMap I I (Subtype.val : A → M) contMDiff_subtype_val).app
        (op (SimplexCategory.mk n))) := by
  intro σ τ h
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of A) (op (SimplexCategory.mk n))).injective
  ext x
  exact congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of M)
    (op (SimplexCategory.mk n)) z.1 x) h

end CodexAIGC.MixedHodge.SmoothSingular
