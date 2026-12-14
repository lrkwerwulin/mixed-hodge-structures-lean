import CodexAIGCContinuousCochainOpenLiftMaps
import Mathlib.Topology.Sheaves.Flasque

/-! Genuine raw continuous cochain restriction surjectivity, by zero
extension of assignments on actual simplex generators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M : Type} [TopologicalSpace M]

def continuousOpenCochainExtension (A : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((continuousNativeChains A).X n)) :
    Module.Dual ℝ ((continuousNativeChains M).X n) := by
  classical
  exact assignmentCochain (continuousNativeSet M) n fun σ =>
    if h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
        (op (SimplexCategory.mk n)) σ x ∈ A then
      φ (simplexGenerator (continuousNativeSet A) n
        (continuousSimplexOpenLift A σ h)) else 0

lemma continuousOpenCochainExtension_restrict (A : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((continuousNativeChains A).X n)) :
    (((openContinuousCochainPullback (Subtype.val : A → M)
      continuous_subtype_val).f n).hom) (continuousOpenCochainExtension A n φ) = φ := by
  classical
  apply simplicialCochain_ext (continuousNativeSet A) n
  intro σ
  let σM := (openContinuousSingularMap (Subtype.val : A → M)
    continuous_subtype_val).app (op (SimplexCategory.mk n)) σ
  have hs : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
      (op (SimplexCategory.mk n)) σM x ∈ A := fun x =>
    (TopCat.toSSetObjEquiv (TopCat.of A) (op (SimplexCategory.mk n)) σ x).2
  have he : continuousSimplexOpenLift A σM hs = σ := by
    apply continuousOpenInclusion_injective A n
    exact continuousSimplexOpenLift_inclusion A σM hs
  change continuousOpenCochainExtension A n φ
    (((openContinuousChainMap (Subtype.val : A → M) continuous_subtype_val).f n).hom
      (simplexGenerator (continuousNativeSet A) n σ)) = _
  rw [openContinuousChainMap_generator]
  unfold continuousOpenCochainExtension
  erw [assignmentCochain_generator]
  rw [dif_pos hs, he]

lemma continuousRawOpenCochainRestriction_surjective (A : Opens M) (n : ℕ) :
    Function.Surjective (((openContinuousCochainPullback
      (Subtype.val : A → M) continuous_subtype_val).f n).hom) := by
  intro φ
  exact ⟨continuousOpenCochainExtension A n φ, continuousOpenCochainExtension_restrict A n φ⟩

end CodexAIGC.MixedHodge.ContinuousSingular
