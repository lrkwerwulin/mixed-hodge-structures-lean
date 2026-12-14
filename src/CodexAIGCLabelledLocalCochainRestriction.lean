import CodexAIGCLabelledLocalCochainGenerator
import CodexAIGCSmoothSingularMapCochains

/-! Actual restriction of a labelled cochain is computed from the local
family's restriction equalities on a common open neighborhood. These
equalities are intermediate data supplied by the genuine finite germ lemma. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
  (U V : J → Opens M) (hc : ∀ x : M, ∃ j, x ∈ V j)

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma labelledLocalCochain_restriction (n : ℕ) (a : localCochainFamily I U n)
    (W : Opens M) (T : J → Prop) (hWU : ∀ j, T j → W ≤ U j)
    (hlabel : ∀ y ∈ W, ∀ j, y ∈ V j → T j)
    (β : Module.Dual ℝ ((smoothSingularChainComplex (M := W) I).X n))
    (hcmp : ∀ j (hj : T j),
      (((smoothSingularCochainPullback I I (Opens.inclusion (hWU j hj))
        (contMDiff_inclusion (hWU j hj))).f n).hom) (a j) = β) :
    (((smoothSingularCochainPullback I I (Subtype.val : W → M)
      contMDiff_subtype_val).f n).hom) (labelledLocalCochain I U V hc n a) = β := by
  classical
  apply simplicialCochain_ext (smoothSingularSet (M := W) I) n
  intro σ
  let σM := (smoothSingularMap I I (Subtype.val : W → M)
    contMDiff_subtype_val).app (op (SimplexCategory.mk n)) σ
  let j := firstVertexLabel I V hc n σM
  have hj : T j := hlabel (smoothSingularVertex σM 0)
    (by change (smoothSingularVertex σ 0).1 ∈ W; exact (smoothSingularVertex σ 0).2)
    j (firstVertexLabel_mem I V hc n σM)
  have hs : localSimplexSupport I U n j σM := by
    intro z
    exact hWU j hj (TopCat.toSSetObjEquiv (TopCat.of W)
      (op (SimplexCategory.mk n)) σ.1 z).2
  have he : smoothSimplexOpenLift I (U j) σM hs =
      (smoothSingularMap I I (Opens.inclusion (hWU j hj))
        (contMDiff_inclusion (hWU j hj))).app (op (SimplexCategory.mk n)) σ := by
    apply smoothSingularOpenInclusion_injective I (U j) n
    rw [smoothSimplexOpenLift_inclusion]
    apply Subtype.ext
    rfl
  change labelledLocalCochain I U V hc n a
    (((smoothSingularChainMap I I (Subtype.val : W → M) contMDiff_subtype_val).f n).hom
      (simplexGenerator (smoothSingularSet (M := W) I) n σ)) = _
  rw [smoothSingularChainMap_generator]
  rw [labelledLocalCochain_generator I U V hc n a σM hs, he]
  have hh := congrArg (fun φ : Module.Dual ℝ ((smoothSingularChainComplex (M := W) I).X n) => φ (simplexGenerator (smoothSingularSet (M := W) I) n σ))
    (hcmp j hj)
  change a j (((smoothSingularChainMap I I (Opens.inclusion (hWU j hj))
    (contMDiff_inclusion (hWU j hj))).f n).hom
      (simplexGenerator (smoothSingularSet (M := W) I) n σ)) = _ at hh
  rw [smoothSingularChainMap_generator] at hh
  exact hh

end CodexAIGC.MixedHodge.SmoothSingular
