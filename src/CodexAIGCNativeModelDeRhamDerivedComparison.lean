import CodexAIGCNativeModelDeRhamAugmentation
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso

/-! Actual de Rham derived global sections
are compared with the right-derived sections of the actual native constant
sheaf using the constructed augmentation. Ordinary global sections and
fine/acyclic sheaf results are not asserted here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
open NativeModuleSheaves
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

abbrev nativeModelDeRhamNatComplex :
    CochainComplex (ModuleSheaf ℝ (TopCat.of E)) ℕ :=
  deRhamSheafComplex (E := E)

def nativeModelDeRhamBoundedComplex :
    CochainComplex.Plus (ModuleSheaf ℝ (TopCat.of E)) :=
  ⟨(nativeModelDeRhamNatComplex (E := E)).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

def nativeModelDeRhamAugmentationPlus :
    nativeSheafObjectAsBoundedComplex ℝ (TopCat.of E)
      (nativeModelConstantRealSheaf (E := E)) ⟶
    nativeModelDeRhamBoundedComplex (E := E) :=
  ObjectProperty.homMk (extendMap
    (show (CochainComplex.single₀ (ModuleSheaf ℝ (TopCat.of E))).obj
      (nativeModelConstantRealSheaf (E := E)) ⟶ nativeModelDeRhamNatComplex (E := E) from
      nativeModelDeRhamAugmentation (E := E)) ComplexShape.embeddingUpNat)

instance nativeModelDeRhamAugmentationPlus_quasiIso :
    QuasiIso (nativeModelDeRhamAugmentationPlus (E := E)).hom := by
  change QuasiIso (extendMap (nativeModelDeRhamAugmentation (E := E))
    ComplexShape.embeddingUpNat)
  infer_instance

def nativeModelDeRhamDerivedIso :
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of E))).Q.obj
      (nativeSheafObjectAsBoundedComplex ℝ (TopCat.of E)
        (nativeModelConstantRealSheaf (E := E)))) ≅
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of E))).Q.obj
      (nativeModelDeRhamBoundedComplex (E := E))) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of E))
  letI : IsIso (W.Q.map (nativeModelDeRhamAugmentationPlus (E := E))) :=
    W.Q_inverts _ (show W (nativeModelDeRhamAugmentationPlus (E := E)) from by
      change QuasiIso (nativeModelDeRhamAugmentationPlus (E := E)).hom
      infer_instance)
  exact asIso (W.Q.map (nativeModelDeRhamAugmentationPlus (E := E)))

/-- Both sides are genuine derived sections, in every natural degree. -/
def nativeModelDeRhamHypercohomologyIso (n : ℕ) :
    (nativeHypercohomologyFunctor ℝ (TopCat.of E) (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of E))).Q.obj
        (nativeModelDeRhamBoundedComplex (E := E))) ≅
    (nativeDerivedGlobalSections ℝ (TopCat.of E) n).obj
      (nativeModelConstantRealSheaf (E := E)) :=
  (nativeHypercohomologyFunctor ℝ (TopCat.of E) (n : ℤ)).mapIso
    (nativeModelDeRhamDerivedIso (E := E)).symm ≪≫
  nativeObjectComplexDerivedGlobalSectionsIso ℝ (TopCat.of E)
    (nativeModelConstantRealSheaf (E := E)) n

end CodexAIGC.MixedHodge.LocalDifferentialForms
