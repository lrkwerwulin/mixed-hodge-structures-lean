import CodexAIGCSmoothSingularGlobalSheafificationQuasiIso
import CodexAIGCNativeGlobalSectionsScalarComparison

/-! The previously constructed genuine whole-open comparison transported
through the canonical native-global-sections evaluation isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeModuleSheaves
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℝ)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

local instance : (NativeSheafCoefficients.wholeSections (TopCat.of M)
    ℝ).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ)

def nativeSmoothSingularSheafGlobalSectionsComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  ((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).obj
    (smoothSingularSheafComplex (M := M) I)

def nativeSmoothSingularSheafGlobalSectionsIso :
    nativeSmoothSingularSheafGlobalSectionsComplex (M := M) I ≅
      smoothSingularSheafGlobalSectionsComplex (M := M) I :=
  (NatIso.mapHomologicalComplex
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ) (.up ℕ)).app
      (smoothSingularSheafComplex (M := M) I)

def nativeSmoothSingularGlobalSheafificationUnit :
    smoothSingularCochainComplex (M := M) I ⟶
      nativeSmoothSingularSheafGlobalSectionsComplex (M := M) I :=
  smoothSingularGlobalSheafificationUnit (M := M) I ≫
    (nativeSmoothSingularSheafGlobalSectionsIso (M := M) I).inv

lemma nativeSmoothSingularGlobalSheafificationUnit_whole :
    nativeSmoothSingularGlobalSheafificationUnit (M := M) I ≫
      (nativeSmoothSingularSheafGlobalSectionsIso (M := M) I).hom =
    smoothSingularGlobalSheafificationUnit (M := M) I := by
  simp [nativeSmoothSingularGlobalSheafificationUnit]

variable [ParacompactSpace M] [NormalSpace M]

instance nativeSmoothSingularGlobalSheafificationUnit_quasiIso :
    QuasiIso (nativeSmoothSingularGlobalSheafificationUnit (M := M) I) := by
  unfold nativeSmoothSingularGlobalSheafificationUnit
  infer_instance

end CodexAIGC.MixedHodge.SmoothSingular
