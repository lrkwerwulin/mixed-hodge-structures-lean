import CodexAIGCManifoldClassicalLocalContractibility
import CodexAIGCContinuousConstantSheafAugmentationQuasiIso

/-! The actual constant-sheaf continuous singular resolution on a
boundaryless real manifold, with local contractibility proved from its charts. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

include I in
lemma manifoldContinuousConstantSheafAugmentation_quasiIso :
    QuasiIso (continuousConstantSheafAugmentation R M) :=
  continuousConstantSheafAugmentation_quasiIso R (manifold_locallyContractible I)

end CodexAIGC.MixedHodge.ContinuousSingular
