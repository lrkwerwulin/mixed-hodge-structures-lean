import CodexAIGCManifoldIntegrationSheafQuasiIso
import CodexAIGCManifoldDeRhamDerivedComparison

/-! Derived sections of the actual sheafified smooth singular complex are
canonically compared with derived sections of the native constant sheaf.
This is not a comparison with raw global singular cochains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeModuleSheaves ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

def nativeSmoothSingularSheafBoundedComplex :
    CochainComplex.Plus (ModuleSheaf ℝ (TopCat.of M)) :=
  ⟨(smoothSingularSheafComplex (M := M) I).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

def nativeSmoothSingularSheafAugmentationPlus :
    nativeSheafObjectAsBoundedComplex ℝ (TopCat.of M)
      (nativeManifoldConstantRealSheaf (M := M)) ⟶
    nativeSmoothSingularSheafBoundedComplex (M := M) I :=
  ObjectProperty.homMk (extendMap
    (manifoldConstantSmoothSingularAugmentation (M := M) I) ComplexShape.embeddingUpNat)

instance nativeSmoothSingularSheafAugmentationPlus_quasiIso :
    QuasiIso (nativeSmoothSingularSheafAugmentationPlus (M := M) I).hom := by
  change QuasiIso (extendMap (manifoldConstantSmoothSingularAugmentation (M := M) I)
    ComplexShape.embeddingUpNat)
  infer_instance

def nativeSmoothSingularSheafDerivedIso :
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
      (nativeSheafObjectAsBoundedComplex ℝ (TopCat.of M)
        (nativeManifoldConstantRealSheaf (M := M)))) ≅
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
      (nativeSmoothSingularSheafBoundedComplex (M := M) I)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))
  letI : IsIso (W.Q.map (nativeSmoothSingularSheafAugmentationPlus (M := M) I)) :=
    W.Q_inverts _ (show W (nativeSmoothSingularSheafAugmentationPlus (M := M) I) from by
      change QuasiIso (nativeSmoothSingularSheafAugmentationPlus (M := M) I).hom
      infer_instance)
  exact asIso (W.Q.map (nativeSmoothSingularSheafAugmentationPlus (M := M) I))

def nativeSmoothSingularSheafHypercohomologyIso (n : ℕ) :
    (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
        (nativeSmoothSingularSheafBoundedComplex (M := M) I)) ≅
    (nativeDerivedGlobalSections ℝ (TopCat.of M) n).obj
      (nativeManifoldConstantRealSheaf (M := M)) :=
  (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).mapIso
    (nativeSmoothSingularSheafDerivedIso (M := M) I).symm ≪≫
  nativeObjectComplexDerivedGlobalSectionsIso ℝ (TopCat.of M)
    (nativeManifoldConstantRealSheaf (M := M)) n

end CodexAIGC.MixedHodge.SmoothSingular
