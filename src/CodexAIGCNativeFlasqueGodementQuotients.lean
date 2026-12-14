import CodexAIGCNativeFlasqueSectionsShortExact
import CodexAIGCNativeGodementFlasque
import CodexAIGCNativeGodementResolutionComplex

/-! Actual flasque Godement quotients and their iterates. Each quotient
inherits flasqueness from the actual short exact augmentation sequence;
actual global sections of its quotient projection are epimorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open NativeGodement
variable {M : Type} [TopologicalSpace M]

lemma realGodementQuotient_isFlasque (A : ModuleSheaf ℝ (TopCat.of M))
    [TopCat.Sheaf.IsFlasque A] :
    TopCat.Sheaf.IsFlasque ((quotientFunctor ℝ (TopCat.of M)).obj A) := by
  let S := augmentationQuotientEvaluatedShortComplex ℝ (TopCat.of M) A
  letI : TopCat.Sheaf.IsFlasque S.X₁ := by
    change TopCat.Sheaf.IsFlasque A
    infer_instance
  letI : TopCat.Sheaf.IsFlasque S.X₂ := realGodement_isFlasque A
  exact ModuleSheafFlasque.of_shortExact_of_isFlasque₁₂
    (augmentationQuotientEvaluatedShortComplex_shortExact ℝ (TopCat.of M) A)

lemma realGodementQuotientIter_isFlasque (A : ModuleSheaf ℝ (TopCat.of M))
    [TopCat.Sheaf.IsFlasque A] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((quotientIterFunctor ℝ (TopCat.of M) n).obj A) := by
  induction n with
  | zero => change TopCat.Sheaf.IsFlasque A; infer_instance
  | succ n ih =>
    letI := ih
    exact realGodementQuotient_isFlasque
      ((quotientIterFunctor ℝ (TopCat.of M) n).obj A)

lemma realGodementQuotientProjection_globalSections_epi
    (A : ModuleSheaf ℝ (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] :
    Epi ((nativeGlobalSections ℝ (TopCat.of M)).map
      ((quotientProjection ℝ (TopCat.of M)).app A)) := by
  letI : TopCat.Sheaf.IsFlasque
      (augmentationQuotientEvaluatedShortComplex ℝ (TopCat.of M) A).X₁ := by
    change TopCat.Sheaf.IsFlasque A
    infer_instance
  exact (nativeFlasqueGlobalSections_shortExact
    (augmentationQuotientEvaluatedShortComplex ℝ (TopCat.of M) A)
    (augmentationQuotientEvaluatedShortComplex_shortExact ℝ (TopCat.of M) A)).epi_g

end CodexAIGC.MixedHodge.NativeModuleSheaves
