import CodexAIGCComplexSmoothSheaf
import CodexAIGCRestrictionAcyclicity
import CodexAIGCManifoldFormSmoothModuleRealization
import CodexAIGCNativeCycleGlobalSectionsAcyclic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
attribute [local instance] Abelian.hasFiniteBiproducts
namespace CodexAIGC.ComplexSmoothGammaAcyclic
open CodexAIGC.MixedHodge.ManifoldDifferentialForms
open CodexAIGC.MixedHodge.NativeModuleSheaves CodexAIGC.MixedHodge.NativeSheafCoefficients
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def realSheaf (p : ℕ) : ModuleSheaf ℝ (TopCat.of M) :=
  ⟨ComplexSmoothSheaf.restricted I p,ComplexSmoothSheaf.restricted_isSheaf I p⟩

def rawSheaf (p : ℕ) : ModuleSheaf ℂ (TopCat.of M) :=
  ⟨ComplexSmoothPresheafResolution.presheaf I p,ComplexSmoothSheaf.isSheaf I p⟩

def re (p : ℕ) : realSheaf (M := M) I p ⟶ manifoldDifferentialFormSheaf I p :=
  ObjectProperty.homMk (ComplexSmoothSheaf.re I p)

def im (p : ℕ) : realSheaf (M := M) I p ⟶ manifoldDifferentialFormSheaf I p :=
  ObjectProperty.homMk (ComplexSmoothSheaf.im I p)

def partsCone (p : ℕ) : BinaryFan (manifoldDifferentialFormSheaf (M := M) I p)
    (manifoldDifferentialFormSheaf I p) := BinaryFan.mk (re I p) (im I p)

def partsCone_isLimit (p : ℕ) : IsLimit (partsCone (M := M) I p) := by
  apply isLimitOfReflectsOfMapIsLimit (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of M))
    (re I p) (im I p)
  exact ComplexSmoothSheaf.partsCone_isLimit I p

def partsIso (p : ℕ) : realSheaf (M := M) I p ≅
    manifoldDifferentialFormSheaf (M := M) I p ⊞ manifoldDifferentialFormSheaf (M := M) I p :=
  IsLimit.conePointUniqueUpToIso (partsCone_isLimit (M := M) I p)
    (BinaryBiproduct.isLimit (manifoldDifferentialFormSheaf (M := M) I p)
      (manifoldDifferentialFormSheaf (M := M) I p))

def sheafifiedPartsIso (p : ℕ) :
    (restrict (TopCat.of M) (algebraMap ℝ ℂ)).obj
      ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).obj
        (ComplexSmoothPresheafResolution.presheaf I p)) ≅
      manifoldDifferentialFormSheaf (M := M) I p ⊞ manifoldDifferentialFormSheaf (M := M) I p := by
  let A := rawSheaf (M := M) I p
  let e : (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).obj
      (ComplexSmoothPresheafResolution.presheaf I p) ≅ A :=
    asIso ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).counit.app A)
  exact (restrict (TopCat.of M) (algebraMap ℝ ℂ)).mapIso e ≪≫ partsIso I p

theorem globalSectionsAcyclic [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] (p : ℕ) :
    NativeGlobalSectionsAcyclic ℂ (TopCat.of M)
      ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℂ)).obj
        (ComplexSmoothPresheafResolution.presheaf I p)) := by
  have hf : (algebraMap ℝ ℂ).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  apply RestrictionAcyclicity.of_restrict (TopCat.of M) (algebraMap ℝ ℂ) hf
  apply nativeGlobalSectionsAcyclic_of_iso ℝ (TopCat.of M) (sheafifiedPartsIso I p).symm
  exact nativeGlobalSectionsAcyclic_biprod ℝ (TopCat.of M) _ _
    (manifoldDifferentialFormSheaf_globalSectionsAcyclic I p)
    (manifoldDifferentialFormSheaf_globalSectionsAcyclic I p)

end CodexAIGC.ComplexSmoothGammaAcyclic
