import CodexAIGCNativeContinuousSingularGlobalSheafification
import CodexAIGCContinuousSingularSheafGlobalSectionsAcyclic
import CodexAIGCContinuousConstantSheafAugmentationQuasiIso
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso
import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeComplexFunctorExtendIso

/-! Actual raw real continuous singular cohomology computes native derived
sections of the actual constant real sheaf on metrizable classically locally
contractible spaces. Local resolution and Gamma acyclicity are proved inputs
from the genuine space, not desired comparison hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeModuleSheaves
variable {M : Type} [TopologicalSpace M]

abbrev nativeContinuousConstantRealSheaf : ModuleSheaf ℝ (TopCat.of M) :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
    (ModuleCat.of ℝ ℝ)

def nativeContinuousSingularSheafAugmentationPlus :
    nativeSheafObjectAsBoundedComplex ℝ (TopCat.of M)
      (nativeContinuousConstantRealSheaf (M := M)) ⟶
    nativeContinuousSingularSheafBoundedComplex (M := M) :=
  ObjectProperty.homMk (extendMap (continuousConstantSheafAugmentation ℝ M)
    ComplexShape.embeddingUpNat)

lemma nativeContinuousSingularSheafAugmentationPlus_quasiIso
    (hLC : LocallyContractibleSpace M) :
    QuasiIso (nativeContinuousSingularSheafAugmentationPlus (M := M)).hom := by
  letI := continuousConstantSheafAugmentation_quasiIso ℝ hLC
  change QuasiIso (extendMap (continuousConstantSheafAugmentation ℝ M)
    ComplexShape.embeddingUpNat)
  infer_instance

def nativeContinuousSingularSheafDerivedIso (hLC : LocallyContractibleSpace M) :
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
      (nativeSheafObjectAsBoundedComplex ℝ (TopCat.of M)
        (nativeContinuousConstantRealSheaf (M := M)))) ≅
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
      (nativeContinuousSingularSheafBoundedComplex (M := M))) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))
  letI : QuasiIso (nativeContinuousSingularSheafAugmentationPlus (M := M)).hom :=
    nativeContinuousSingularSheafAugmentationPlus_quasiIso hLC
  letI : IsIso (W.Q.map (nativeContinuousSingularSheafAugmentationPlus (M := M))) :=
    W.Q_inverts _ (show W (nativeContinuousSingularSheafAugmentationPlus (M := M)) from by
      change QuasiIso (nativeContinuousSingularSheafAugmentationPlus (M := M)).hom
      infer_instance)
  exact asIso (W.Q.map (nativeContinuousSingularSheafAugmentationPlus (M := M)))

def nativeContinuousSingularSheafHypercohomologyIso
    (hLC : LocallyContractibleSpace M) (n : ℕ) :
    (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
        (nativeContinuousSingularSheafBoundedComplex (M := M))) ≅
    (nativeDerivedGlobalSections ℝ (TopCat.of M) n).obj
      (nativeContinuousConstantRealSheaf (M := M)) :=
  (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).mapIso
    (nativeContinuousSingularSheafDerivedIso hLC).symm ≪≫
  nativeObjectComplexDerivedGlobalSectionsIso ℝ (TopCat.of M)
    (nativeContinuousConstantRealSheaf (M := M)) n

local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℝ)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

variable [MetrizableSpace M]

def nativeContinuousSingularHypercohomologyGlobalIso (n : ℕ) :
    (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
        (nativeContinuousSingularSheafBoundedComplex (M := M))) ≅
    (nativeContinuousSingularSheafGlobalSectionsComplex (M := M)).homology n :=
  nativeAcyclicHypercohomologyComputedIso ℝ (TopCat.of M)
    (nativeContinuousSingularSheafBoundedComplex (M := M))
    (nativeContinuousSingularSheafTerm_globalSectionsAcyclic (M := M)) (n : ℤ) ≪≫
  (homologyFunctor (ModuleCat.{0} ℝ) (.up ℤ) (n : ℤ)).mapIso
    (nativeFunctorMapComplexExtendIso (nativeGlobalSections ℝ (TopCat.of M))
      (continuousCochainSheafComplex ℝ M) ComplexShape.embeddingUpNat) ≪≫
  (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).obj
    (continuousCochainSheafComplex ℝ M)).extendHomologyIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)

def continuousSingularCohomologyDerivedGlobalSectionsIso
    (hLC : LocallyContractibleSpace M) (n : ℕ) :
    (continuousSingularCochainComplex (M := M)).homology n ≅
      (nativeDerivedGlobalSections ℝ (TopCat.of M) n).obj
        (nativeContinuousConstantRealSheaf (M := M)) :=
  asIso (HomologicalComplex.homologyMap
      (nativeContinuousSingularGlobalSheafificationUnit (M := M)) n) ≪≫
    (nativeContinuousSingularHypercohomologyGlobalIso (M := M) n).symm ≪≫
    nativeContinuousSingularSheafHypercohomologyIso hLC n

end CodexAIGC.MixedHodge.ContinuousSingular
