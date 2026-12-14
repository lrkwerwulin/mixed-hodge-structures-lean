import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomology
import CodexAIGCContinuousConstantSheafAugmentationQuasiIso
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso
import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeComplexFunctorExtendIso
import CodexAIGCNativeGlobalSectionsScalarComparison

/-!
# Rational continuous singular cohomology and the Chapter-IV sheaf model

The source is the existing rational continuous singular cochain complex,
extended by zero to integer degrees. The target is the existing Chapter-IV
constant-sheaf hypercohomology. The comparison is fixed by three actual
maps: the sheafification unit on the whole space, the native acyclic
hypercohomology computation, and the inverse of the constant-sheaf
augmentation. It is not chosen from an unspecified isomorphism type.

The arbitrary-coefficient local constant-sheaf resolution is reused.
The rational global sheafification quasi-isomorphism, rational termwise
global-section acyclicity, and compatibility with the specified continuous
pullback are pending proof obligations. Existing real-coefficient proofs
are not silently treated as rational proofs. No MHS is constructed here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.RationalSingularComparison

open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.ContinuousSingular
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafCoefficients

local instance nativeSections_preservesZero (T : TopCat) :
    (nativeGlobalSections ℚ T).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology T)
      (ModuleCat.{0} ℚ)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

local instance wholeSections_preservesZero (T : TopCat) :
    (wholeSections T ℚ).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (globalSectionsWholeIso T ℚ)

/-- The actual rational cochain sheaf, extended by zero below degree zero. -/
def sheafPlus (T : TopCat) : CochainComplex.Plus (ModuleSheaf ℚ T) :=
  ⟨(continuousCochainSheafComplex ℚ T).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

/-- Sections of the actual rational singular-cochain sheaf in natural degrees. -/
def sectionsNat (T : TopCat) : CochainComplex (ModuleCat ℚ) ℕ :=
  ((nativeGlobalSections ℚ T).mapHomologicalComplex (.up ℕ)).obj
    (continuousCochainSheafComplex ℚ T)

/-- Sections of the same sheaf complex in integer degrees. -/
def sections (T : TopCat) : CochainComplex (ModuleCat ℚ) ℤ :=
  ((nativeGlobalSections ℚ T).mapHomologicalComplex (.up ℤ)).obj (sheafPlus T).obj

/-- The literal inclusion of the whole open subspace. -/
def topInclusion (T : TopCat) : TopCat.of (⊤ : Opens T) ⟶ T :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The actual sheafification-adjunction unit evaluated on the whole open. -/
def topSheafificationUnit (T : TopCat) :
    Sec05.singularCochainsNat (TopCat.of (⊤ : Opens T)) ⟶
      ((wholeSections T ℚ).mapHomologicalComplex (.up ℕ)).obj
        (continuousCochainSheafComplex ℚ T) :=
  (((evaluation (Opens T)ᵒᵖ (ModuleCat ℚ)).obj (op ⊤)).mapHomologicalComplex
    (.up ℕ)).map
      ((NatTrans.mapHomologicalComplex
        (sheafificationAdjunction (Opens.grothendieckTopology T)
          (ModuleCat ℚ)).unit (.up ℕ)).app
            (continuousCochainPresheafComplex ℚ T))

/-- Native global sections are identified with sections over the whole open. -/
def sectionsNatWholeIso (T : TopCat) :
    sectionsNat T ≅
      ((wholeSections T ℚ).mapHomologicalComplex (.up ℕ)).obj
        (continuousCochainSheafComplex ℚ T) :=
  (NatIso.mapHomologicalComplex (globalSectionsWholeIso T ℚ) (.up ℕ)).app
    (continuousCochainSheafComplex ℚ T)

/-- The prescribed raw-cochain to sheaf-sections comparison, over ℚ. -/
def sheafificationUnitNat (T : TopCat) :
    Sec05.singularCochainsNat T ⟶ sectionsNat T :=
  Sec05.singularCochainPullbackNat (topInclusion T) ≫
    topSheafificationUnit T ≫ (sectionsNatWholeIso T).inv

/-- Pending rational analogue of the existing real global sheafification
comparison. The map in the conclusion is the actual unit defined above. -/
theorem sheafificationUnitNat_quasiIso (T : TopCat) [MetrizableSpace T] :
    QuasiIso (sheafificationUnitNat T) := by
  sorry

/-- Extension of the prescribed unit, followed by the canonical comparison
between extending a complex and applying global sections. -/
def sheafificationUnit (T : TopCat) :
    Sec05.singularCochains T ⟶ sections T :=
  extendMap (sheafificationUnitNat T) ComplexShape.embeddingUpNat ≫
    (nativeFunctorMapComplexExtendIso (nativeGlobalSections ℚ T)
      (continuousCochainSheafComplex ℚ T) ComplexShape.embeddingUpNat).inv

theorem sheafificationUnit_quasiIso (T : TopCat) [MetrizableSpace T] :
    QuasiIso (sheafificationUnit T) := by
  letI : QuasiIso (sheafificationUnitNat T) := sheafificationUnitNat_quasiIso T
  unfold sheafificationUnit
  infer_instance

/-- Pending rational termwise global-section acyclicity. The negative
terms are the genuine zero extension; no negative-degree groups are added. -/
theorem sheafTerm_globalSectionsAcyclic (T : TopCat) [MetrizableSpace T] (i : ℤ) :
    NativeGlobalSectionsAcyclic ℚ T ((sheafPlus T).obj.X i) := by
  sorry

/-- The existing constant-sheaf augmentation, extended to integer degrees. -/
def augmentationPlus (T : TopCat) :
    nativeSheafObjectAsBoundedComplex ℚ T (Ch04.constantSheaf ℚ T) ⟶
      sheafPlus T :=
  ObjectProperty.homMk (extendMap (continuousConstantSheafAugmentation ℚ T)
    ComplexShape.embeddingUpNat)

/-- This local comparison is already proved for arbitrary commutative
coefficients, and is specialized here to ℚ without a new proof obligation. -/
theorem augmentationPlus_quasiIso (T : TopCat) (hLC : LocallyContractibleSpace T) :
    QuasiIso (augmentationPlus T).hom := by
  letI := continuousConstantSheafAugmentation_quasiIso ℚ hLC
  change QuasiIso (extendMap (continuousConstantSheafAugmentation ℚ T)
    ComplexShape.embeddingUpNat)
  infer_instance

/-- The derived isomorphism is the image of the specified augmentation. -/
def augmentationDerivedIso (T : TopCat) (hLC : LocallyContractibleSpace T) :
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℚ T)).Q.obj
      (nativeSheafObjectAsBoundedComplex ℚ T (Ch04.constantSheaf ℚ T))) ≅
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℚ T)).Q.obj (sheafPlus T)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℚ T)
  letI : QuasiIso (augmentationPlus T).hom := augmentationPlus_quasiIso T hLC
  letI : IsIso (W.Q.map (augmentationPlus T)) :=
    W.Q_inverts _ (show W (augmentationPlus T) from by
      change QuasiIso (augmentationPlus T).hom
      infer_instance)
  exact asIso (W.Q.map (augmentationPlus T))

/-- The extended degree-zero constant sheaf and the Chapter-IV constant
complex are related by the standard extension/single-complex isomorphism. -/
def constantSingleIso (T : TopCat) :
    nativeSheafObjectAsBoundedComplex ℚ T (Ch04.constantSheaf ℚ T) ≅
      Ch04.constantPlus ℚ T :=
  ObjectProperty.isoMk _
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
      (Ch04.constantSheaf ℚ T) 0 0 rfl)

/-- Inverting the actual constant augmentation computes ordinary sheaf
cohomology in every integer degree, including the negative degrees. -/
def sheafHypercohomologyIso (T : TopCat) (hLC : LocallyContractibleSpace T) (n : ℤ) :
    Ch04.hypercohomology ℚ T (sheafPlus T) n ≅ Ch04.ordinaryCohomology ℚ T n :=
  (nativeHypercohomologyFunctor ℚ T n).mapIso
    (augmentationDerivedIso T hLC).symm ≪≫
  (((CochainComplex.Plus.quasiIso (ModuleSheaf ℚ T)).Q) ⋙
    nativeHypercohomologyFunctor ℚ T n).mapIso (constantSingleIso T)

/-- The fixed rational singular-to-sheaf comparison. Its ingredients are
the actual unit, native acyclic computation, and inverse augmentation. -/
def comparisonIso (T : TopCat) [MetrizableSpace T]
    (hLC : LocallyContractibleSpace T) (n : ℤ) :
    (Sec05.singularCochains T).homology n ≅ Ch04.ordinaryCohomology ℚ T n := by
  letI : QuasiIso (sheafificationUnit T) := sheafificationUnit_quasiIso T
  exact asIso (HomologicalComplex.homologyMap (sheafificationUnit T) n) ≪≫
    (nativeAcyclicHypercohomologyComputedIso ℚ T (sheafPlus T)
      (sheafTerm_globalSectionsAcyclic T) n).symm ≪≫
    sheafHypercohomologyIso T hLC n

/-- Naturality for the two pre-existing actual pullbacks. This is a
separate pending comparison theorem, not an arbitrary commuting-square
hypothesis supplied by a caller. -/
theorem comparisonIso_naturality {S T : TopCat}
    [MetrizableSpace S] [MetrizableSpace T]
    (hS : LocallyContractibleSpace S) (hT : LocallyContractibleSpace T)
    (f : S ⟶ T) (n : ℤ) :
    HomologicalComplex.homologyMap (Sec05.singularCochainPullback f) n ≫
        (comparisonIso S hS n).hom =
      (comparisonIso T hT n).hom ≫ Ch04.ordinaryContinuousPullback ℚ f n := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.RationalSingularComparison
