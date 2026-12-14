import CodexAIGCRealSheafificationSectionsNaturality
import CodexAIGCNativeSmoothSingularGlobalSheafification
import CodexAIGCManifoldDeRhamGlobalSectionsIso
import CodexAIGCSmoothSingularSheafAugmentation

/-! The actual raw integration cochain map has the canonical whole-open
sheafification square. The construction uses genuine open pullbacks and
adjunction-unit naturality, not a postulated compatibility square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open RealSheafificationCochains ManifoldDifferentialForms NativeModuleSheaves
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldGlobalFormSheafificationUnit :
    manifoldDeRhamComplex (M := M) I ⟶
      sheafifiedSectionsComplex (manifoldFormPresheafComplex (M := M) I) ⊤ :=
  manifoldDeRhamPullback I I (Subtype.val : (⊤ : Opens M) → M)
    contMDiff_subtype_val ≫ unitSectionsMap (manifoldFormPresheafComplex I) ⊤

lemma integrationCochainMap_topOpen_square :
    integrationCochainMap (M := M) I ≫ (smoothSingularTopOpenCochainIso (M := M) I).hom =
      manifoldDeRhamPullback I I (Subtype.val : (⊤ : Opens M) → M)
        contMDiff_subtype_val ≫ integrationCochainMap (M := (⊤ : Opens M)) I := by
  exact integrationCochainMap_naturality I I (Subtype.val : (⊤ : Opens M) → M)
    contMDiff_subtype_val

lemma integrationCochainMap_globalSheafification_square :
    integrationCochainMap (M := M) I ≫ smoothSingularGlobalSheafificationUnit (M := M) I =
      manifoldGlobalFormSheafificationUnit (M := M) I ≫
        sheafifiedSectionsMap (integrationPresheafCochainMap (M := M) I) ⊤ := by
  change integrationCochainMap (M := M) I ≫
      ((smoothSingularTopOpenCochainIso (M := M) I).hom ≫
        unitSectionsMap (smoothSingularPresheafComplex (M := M) I) ⊤) = _
  rw [←Category.assoc,integrationCochainMap_topOpen_square,Category.assoc]
  have hn := unitSectionsMap_naturality
    (integrationPresheafCochainMap (M := M) I) (⊤ : Opens M)
  change integrationCochainMap (M := (⊤ : Opens M)) I ≫
    unitSectionsMap (smoothSingularPresheafComplex (M := M) I) ⊤ = _ at hn
  rw [hn]
  exact (Category.assoc _ _ _).symm

lemma nativeManifoldIntegration_wholeSections_square :
    (manifoldDeRhamGlobalSectionsComplexIso (M := M) I).inv ≫
        (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).map
          (nativeManifoldIntegrationSheafMap (M := M) I)) ≫
        (nativeSmoothSingularSheafGlobalSectionsIso (M := M) I).hom =
      manifoldGlobalFormSheafificationUnit (M := M) I ≫
        sheafifiedSectionsMap (integrationPresheafCochainMap (M := M) I) ⊤ := by
  apply HomologicalComplex.Hom.ext
  funext n
  let e := NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) ℝ
  let A := manifoldDifferentialFormSheaf (M := M) I n
  let B := (smoothSingularSheafComplex (M := M) I).X n
  let a := (nativeManifoldIntegrationSheafMap (M := M) I).f n
  let p := (manifoldTopOpenFormEquiv (M := M) I n).toModuleIso
  have hn := e.hom.naturality a
  change (nativeGlobalSections ℝ (TopCat.of M)).map a ≫ (e.app B).hom =
    (e.app A).hom ≫ a.hom.app (op ⊤) at hn
  change (p.inv ≫ (e.app A).inv) ≫
      (nativeGlobalSections ℝ (TopCat.of M)).map a ≫ (e.app B).hom = _
  rw [Category.assoc,hn]
  simp only [Iso.inv_hom_id_assoc]
  rfl

lemma integrationCochainMap_nativeGamma_square :
    integrationCochainMap (M := M) I ≫
        nativeSmoothSingularGlobalSheafificationUnit (M := M) I =
      (manifoldDeRhamGlobalSectionsComplexIso (M := M) I).inv ≫
        (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).map
          (nativeManifoldIntegrationSheafMap (M := M) I)) := by
  apply (cancel_mono (nativeSmoothSingularSheafGlobalSectionsIso (M := M) I).hom).mp
  rw [Category.assoc,nativeSmoothSingularGlobalSheafificationUnit_whole]
  exact (integrationCochainMap_globalSheafification_square (M := M) I).trans
    (nativeManifoldIntegration_wholeSections_square (M := M) I).symm

end CodexAIGC.MixedHodge.SmoothSingular
