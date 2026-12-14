import CodexAIGCContinuousSingularGlobalSheafificationQuasiIso
import CodexAIGCNativeGlobalSectionsScalarComparison

/-! The previously constructed genuine whole-open comparison transported
through the canonical native-global-sections evaluation isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeModuleSheaves
variable {M : Type} [TopologicalSpace M]

local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℝ)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

local instance : (NativeSheafCoefficients.wholeSections (TopCat.of M)
    ℝ).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ)

def nativeContinuousSingularSheafGlobalSectionsComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  ((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).obj
    (continuousCochainSheafComplex ℝ M)

def nativeContinuousSingularSheafGlobalSectionsIso :
    nativeContinuousSingularSheafGlobalSectionsComplex (M := M) ≅
      continuousSingularSheafGlobalSectionsComplex (M := M) :=
  (NatIso.mapHomologicalComplex
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ) (.up ℕ)).app
      (continuousCochainSheafComplex ℝ M)

def nativeContinuousSingularGlobalSheafificationUnit :
    continuousSingularCochainComplex (M := M) ⟶
      nativeContinuousSingularSheafGlobalSectionsComplex (M := M) :=
  continuousSingularGlobalSheafificationUnit (M := M) ≫
    (nativeContinuousSingularSheafGlobalSectionsIso (M := M) ).inv

lemma nativeContinuousSingularGlobalSheafificationUnit_whole :
    nativeContinuousSingularGlobalSheafificationUnit (M := M) ≫
      (nativeContinuousSingularSheafGlobalSectionsIso (M := M) ).hom =
    continuousSingularGlobalSheafificationUnit (M := M) := by
  simp [nativeContinuousSingularGlobalSheafificationUnit]

variable [MetrizableSpace M]

instance nativeContinuousSingularGlobalSheafificationUnit_quasiIso :
    QuasiIso (nativeContinuousSingularGlobalSheafificationUnit (M := M) ) := by
  unfold nativeContinuousSingularGlobalSheafificationUnit
  infer_instance

end CodexAIGC.MixedHodge.ContinuousSingular
