import CodexAIGCSmoothContinuousConstantAugmentation
import CodexAIGCManifoldContinuousConstantSheafResolution
import CodexAIGCManifoldIntegrationSheafQuasiIso

/-! The actual restriction from continuous to smooth singular sheaf
complexes is a quasi-isomorphism: both genuine constant augmentations and
the proved coefficient-change square identify its composition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ContinuousSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

lemma smoothContinuousSheafComparison_quasiIso :
    QuasiIso (smoothContinuousSheafComparison (M := M) I) := by
  let e := (CochainComplex.single₀
    (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M))).mapIso (liftedRealConstantSheafIso M)
  let a := e.hom ≫ continuousConstantSheafAugmentation ℝ M
  letI : QuasiIso (continuousConstantSheafAugmentation ℝ M) :=
    manifoldContinuousConstantSheafAugmentation_quasiIso ℝ I
  letI : QuasiIso a := by dsimp only [a]; infer_instance
  letI : QuasiIso (a ≫ smoothContinuousSheafComparison I) := by
    dsimp only [a, e]
    rw [Category.assoc]
    change QuasiIso ((CochainComplex.single₀
      (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M))).map
        (liftedRealConstantSheafIso M).hom ≫
      continuousConstantSheafAugmentation ℝ M ≫ smoothContinuousSheafComparison I)
    rw [smoothContinuous_constantAugmentation_square]
    infer_instance
  exact quasiIso_of_comp_left a (smoothContinuousSheafComparison I)

end CodexAIGC.MixedHodge.SmoothSingular
