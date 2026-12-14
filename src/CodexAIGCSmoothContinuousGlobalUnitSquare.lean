import CodexAIGCSmoothContinuousSheafComparison
import CodexAIGCNativeContinuousSingularGlobalSheafification
import CodexAIGCNativeSmoothSingularGlobalSheafification
import CodexAIGCRealSheafificationSectionsNaturality

/-! The actual restriction from continuous to smooth raw cochains has the
canonical global sheafification square, derived from genuine open pullbacks
and adjunction-unit naturality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ContinuousSingular NativeModuleSheaves RealSheafificationCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma smoothContinuous_topOpen_square :
    smoothSingularCochainRestriction (M := M) I ≫
      (smoothSingularTopOpenCochainIso (M := M) I).hom =
    (continuousSingularTopOpenCochainIso (M := M)).hom ≫
      smoothSingularCochainRestriction (M := (⊤ : Opens M)) I := by
  exact (smoothSingularCochainRestriction_naturality I I
    (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val).symm

lemma smoothContinuous_globalSheafification_square :
    smoothSingularCochainRestriction (M := M) I ≫
      smoothSingularGlobalSheafificationUnit (M := M) I =
    continuousSingularGlobalSheafificationUnit (M := M) ≫
      sheafifiedSectionsMap (smoothContinuousPresheafComparison (M := M) I) ⊤ := by
  change smoothSingularCochainRestriction (M := M) I ≫
      ((smoothSingularTopOpenCochainIso (M := M) I).hom ≫
        unitSectionsMap (smoothSingularPresheafComplex (M := M) I) ⊤) = _
  rw [←Category.assoc,smoothContinuous_topOpen_square,Category.assoc]
  have hn := unitSectionsMap_naturality
    (smoothContinuousPresheafComparison (M := M) I) (⊤ : Opens M)
  change smoothSingularCochainRestriction (M := (⊤ : Opens M)) I ≫
    unitSectionsMap (smoothSingularPresheafComplex (M := M) I) ⊤ = _ at hn
  rw [hn]
  exact (Category.assoc _ _ _).symm

local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℝ)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance
local instance : (NativeSheafCoefficients.wholeSections (TopCat.of M)
    ℝ).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ)

lemma smoothContinuous_nativeGamma_wholeSections_square :
    (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).map
        (smoothContinuousSheafComparison (M := M) I)) ≫
      (nativeSmoothSingularSheafGlobalSectionsIso (M := M) I).hom =
    (nativeContinuousSingularSheafGlobalSectionsIso (M := M)).hom ≫
      sheafifiedSectionsMap (smoothContinuousPresheafComparison (M := M) I) ⊤ := by
  exact (NatIso.mapHomologicalComplex
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ)
      (.up ℕ)).hom.naturality (smoothContinuousSheafComparison (M := M) I)

lemma smoothContinuous_nativeGamma_square :
    smoothSingularCochainRestriction (M := M) I ≫
      nativeSmoothSingularGlobalSheafificationUnit (M := M) I =
    nativeContinuousSingularGlobalSheafificationUnit (M := M) ≫
      (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).map
        (smoothContinuousSheafComparison (M := M) I)) := by
  apply (cancel_mono (nativeSmoothSingularSheafGlobalSectionsIso (M := M) I).hom).mp
  rw [Category.assoc,nativeSmoothSingularGlobalSheafificationUnit_whole]
  rw [Category.assoc,smoothContinuous_nativeGamma_wholeSections_square]
  rw [←Category.assoc,nativeContinuousSingularGlobalSheafificationUnit_whole]
  exact smoothContinuous_globalSheafification_square (M := M) I

end CodexAIGC.MixedHodge.SmoothSingular
