import CodexAIGCManifoldConstantDeRhamAugmentation
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso

/-! Actual de Rham derived global sections
are compared with the right-derived sections of the actual native constant
sheaf using the constructed augmentation. Ordinary global sections and
fine/acyclic sheaf results are not asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open NativeModuleSheaves
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]
abbrev nativeManifoldConstantRealSheaf :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
    (ModuleCat.of ℝ (ULift ℝ))

abbrev nativeManifoldDeRhamNatComplex :
    CochainComplex (ModuleSheaf ℝ (TopCat.of M)) ℕ :=
  manifoldDeRhamSheafComplex (M := M) I

def nativeManifoldDeRhamBoundedComplex :
    CochainComplex.Plus (ModuleSheaf ℝ (TopCat.of M)) :=
  ⟨(nativeManifoldDeRhamNatComplex (M := M) I).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

def nativeManifoldDeRhamAugmentationPlus :
    nativeSheafObjectAsBoundedComplex ℝ (TopCat.of M)
      (nativeManifoldConstantRealSheaf (M := M)) ⟶
    nativeManifoldDeRhamBoundedComplex (M := M) I :=
  ObjectProperty.homMk (extendMap
    (show (CochainComplex.single₀ (ModuleSheaf ℝ (TopCat.of M))).obj
      (nativeManifoldConstantRealSheaf (M := M)) ⟶ nativeManifoldDeRhamNatComplex (M := M) I from
      manifoldConstantDeRhamAugmentation (M := M) I) ComplexShape.embeddingUpNat)

instance nativeManifoldDeRhamAugmentationPlus_quasiIso :
    QuasiIso (nativeManifoldDeRhamAugmentationPlus (M := M) I).hom := by
  change QuasiIso (extendMap (manifoldConstantDeRhamAugmentation (M := M) I)
    ComplexShape.embeddingUpNat)
  infer_instance

def nativeManifoldDeRhamDerivedIso :
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
      (nativeSheafObjectAsBoundedComplex ℝ (TopCat.of M)
        (nativeManifoldConstantRealSheaf (M := M)))) ≅
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
      (nativeManifoldDeRhamBoundedComplex (M := M) I)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))
  letI : IsIso (W.Q.map (nativeManifoldDeRhamAugmentationPlus (M := M) I)) :=
    W.Q_inverts _ (show W (nativeManifoldDeRhamAugmentationPlus (M := M) I) from by
      change QuasiIso (nativeManifoldDeRhamAugmentationPlus (M := M) I).hom
      infer_instance)
  exact asIso (W.Q.map (nativeManifoldDeRhamAugmentationPlus (M := M) I))

/-- Both sides are genuine derived sections, in every natural degree. -/
def nativeManifoldDeRhamHypercohomologyIso (n : ℕ) :
    (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
        (nativeManifoldDeRhamBoundedComplex (M := M) I)) ≅
    (nativeDerivedGlobalSections ℝ (TopCat.of M) n).obj
      (nativeManifoldConstantRealSheaf (M := M)) :=
  (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).mapIso
    (nativeManifoldDeRhamDerivedIso (M := M) I).symm ≪≫
  nativeObjectComplexDerivedGlobalSectionsIso ℝ (TopCat.of M)
    (nativeManifoldConstantRealSheaf (M := M)) n

end CodexAIGC.MixedHodge.ManifoldDifferentialForms


