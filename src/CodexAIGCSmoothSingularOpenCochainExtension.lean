import CodexAIGCLabelledLocalCochainGenerator
import CodexAIGCSmoothSingularMapCochains

/-! Genuine degreewise extension by zero of native cochain assignments
from an open submanifold. Smoothness is required of simplices, not cochains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def openCochainExtension (A : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := A) I).X n)) :
    Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n) := by
  classical
  exact assignmentCochain (smoothSingularSet (M := M) I) n fun σ =>
    if h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
        (op (SimplexCategory.mk n)) σ.1 x ∈ A then
      φ (simplexGenerator (smoothSingularSet (M := A) I) n
        (smoothSimplexOpenLift I A σ h)) else 0

lemma openCochainExtension_restrict (A : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := A) I).X n)) :
    (((smoothSingularCochainPullback I I (Subtype.val : A → M)
      contMDiff_subtype_val).f n).hom) (openCochainExtension I A n φ) = φ := by
  classical
  apply simplicialCochain_ext (smoothSingularSet (M := A) I) n
  intro σ
  let σM := (smoothSingularMap I I (Subtype.val : A → M)
    contMDiff_subtype_val).app (op (SimplexCategory.mk n)) σ
  have hs : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
      (op (SimplexCategory.mk n)) σM.1 x ∈ A := fun x =>
    (TopCat.toSSetObjEquiv (TopCat.of A) (op (SimplexCategory.mk n)) σ.1 x).2
  have he : smoothSimplexOpenLift I A σM hs = σ := by
    apply smoothSingularOpenInclusion_injective I A n
    exact smoothSimplexOpenLift_inclusion I A σM hs
  change openCochainExtension I A n φ
    (((smoothSingularChainMap I I (Subtype.val : A → M) contMDiff_subtype_val).f n).hom
      (simplexGenerator (smoothSingularSet (M := A) I) n σ)) = _
  rw [smoothSingularChainMap_generator]
  unfold openCochainExtension
  erw [assignmentCochain_generator]
  rw [dif_pos hs, he]
  rfl

lemma rawOpenCochainRestriction_surjective (A : Opens M) (n : ℕ) :
    Function.Surjective (((smoothSingularCochainPullback I I
      (Subtype.val : A → M) contMDiff_subtype_val).f n).hom) := by
  intro φ
  exact ⟨openCochainExtension I A n φ, openCochainExtension_restrict I A n φ⟩

end CodexAIGC.MixedHodge.SmoothSingular
