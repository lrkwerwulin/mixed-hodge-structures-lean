import CodexAIGCLabelledLocalCochainRestriction
import CodexAIGCRelativeOpenCoverLabels

/-! Native cochain assignments on an open domain, labelled by a relative
cover but evaluated in the original manifold's local cochain family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def relativeLabelledCochain (A : Opens M) (U : J → Opens M) (V : J → Opens A)
    (hc : ∀ x : A, ∃ j, x ∈ V j) (n : ℕ) (a : localCochainFamily I U n) :
    Module.Dual ℝ ((smoothSingularChainComplex (M := A) I).X n) := by
  classical
  exact assignmentCochain (smoothSingularSet (M := A) I) n fun σ =>
    let j := firstVertexLabel I V hc n σ
    let σM := (smoothSingularMap I I (Subtype.val : A → M)
      contMDiff_subtype_val).app (op (SimplexCategory.mk n)) σ
    if h : localSimplexSupport I U n j σM then
      a j (simplexGenerator (smoothSingularSet (M := U j) I) n
        (smoothSimplexOpenLift I (U j) σM h)) else 0

lemma relativeLabelledCochain_restriction (A : Opens M)
    (U : J → Opens M) (V : J → Opens A) (hc : ∀ x : A, ∃ j, x ∈ V j)
    (n : ℕ) (a : localCochainFamily I U n) (W : Opens M) (hWA : W ≤ A)
    (T : J → Prop) (hWU : ∀ j, T j → W ≤ U j)
    (hlabel : ∀ y : A, (y : M) ∈ W → ∀ j, y ∈ V j → T j)
    (β : Module.Dual ℝ ((smoothSingularChainComplex (M := W) I).X n))
    (hcmp : ∀ j (hj : T j),
      (((smoothSingularCochainPullback I I (Opens.inclusion (hWU j hj))
        (contMDiff_inclusion (hWU j hj))).f n).hom) (a j) = β) :
    (((smoothSingularCochainPullback I I (Opens.inclusion hWA)
      (contMDiff_inclusion hWA)).f n).hom)
      (relativeLabelledCochain I A U V hc n a) = β := by
  classical
  apply simplicialCochain_ext (smoothSingularSet (M := W) I) n
  intro σ
  let σA := (smoothSingularMap I I (Opens.inclusion hWA)
    (contMDiff_inclusion hWA)).app (op (SimplexCategory.mk n)) σ
  let σM := (smoothSingularMap I I (Subtype.val : A → M)
    contMDiff_subtype_val).app (op (SimplexCategory.mk n)) σA
  let j := firstVertexLabel I V hc n σA
  have hj : T j := hlabel (smoothSingularVertex σA 0)
    (by exact (smoothSingularVertex σ 0).property) j
    (firstVertexLabel_mem I V hc n σA)
  have hs : localSimplexSupport I U n j σM := by
    intro z
    exact hWU j hj (TopCat.toSSetObjEquiv (TopCat.of W)
      (op (SimplexCategory.mk n)) σ.1 z).property
  have he : smoothSimplexOpenLift I (U j) σM hs =
      (smoothSingularMap I I (Opens.inclusion (hWU j hj))
        (contMDiff_inclusion (hWU j hj))).app (op (SimplexCategory.mk n)) σ := by
    apply smoothSingularOpenInclusion_injective I (U j) n
    rw [smoothSimplexOpenLift_inclusion]
    apply Subtype.ext
    rfl
  change relativeLabelledCochain I A U V hc n a
    (((smoothSingularChainMap I I (Opens.inclusion hWA)
      (contMDiff_inclusion hWA)).f n).hom
      (simplexGenerator (smoothSingularSet (M := W) I) n σ)) = _
  rw [smoothSingularChainMap_generator]
  unfold relativeLabelledCochain
  erw [assignmentCochain_generator]
  rw [dif_pos hs, he]
  have hh := congrArg (fun φ : Module.Dual ℝ
      ((smoothSingularChainComplex (M := W) I).X n) =>
      φ (simplexGenerator (smoothSingularSet (M := W) I) n σ)) (hcmp j hj)
  change a j (((smoothSingularChainMap I I (Opens.inclusion (hWU j hj))
    (contMDiff_inclusion (hWU j hj))).f n).hom
      (simplexGenerator (smoothSingularSet (M := W) I) n σ)) = _ at hh
  rw [smoothSingularChainMap_generator] at hh
  exact hh

end CodexAIGC.MixedHodge.SmoothSingular
