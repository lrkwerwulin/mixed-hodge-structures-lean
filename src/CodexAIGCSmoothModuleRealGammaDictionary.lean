import CodexAIGCSmoothModuleGodementComplexComparison
import CodexAIGCSmoothModuleGodementGammaExact
import CodexAIGCNativeGodementSectionsComputation

/-! Real global sections of a smooth module sheaf are canonically its
actual top-open sections with scalars restricted along constant functions.
The dictionary uses the genuine global-sections/evaluation adjoint isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Functor Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothModuleRealSections :
    SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I) ⥤ ModuleCat.{0} ℝ :=
  smoothModuleGlobalSections (M := M) I ⋙
    ModuleCat.restrictScalars (smoothConstantScalarHom (M := M) I ⊤)

instance smoothModuleRealSections_additive :
    (smoothModuleRealSections (M := M) I).Additive := by
  dsimp only [smoothModuleRealSections]
  infer_instance

instance smoothModuleNativeGamma_preservesZeroMorphisms :
    (NativeModuleSheaves.nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [NativeModuleSheaves.nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℝ)).Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

def smoothModuleRealGammaNatIso :
    smoothModuleRealForget (M := M) I ⋙
        NativeModuleSheaves.nativeGlobalSections ℝ (TopCat.of M) ≅
      smoothModuleRealSections (M := M) I :=
  isoWhiskerLeft (smoothModuleRealForget (M := M) I)
    (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℝ) (isTerminalTop : IsTerminal (⊤ : Opens M))) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) (by intro A B f; rfl)

def smoothModuleGodementRealSectionsIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    ((smoothModuleRealSections (M := M) I).mapHomologicalComplex (.up ℕ)).obj
        (smoothModuleGodementResolution I A) ≅
      NativeModuleSheaves.nativeGodementSectionsComplex ℝ (TopCat.of M)
        ((smoothModuleRealForget (M := M) I).obj A) := by
  let K := smoothModuleGodementResolution I A
  let e := smoothModuleRealGammaNatIso (M := M) I
  let t : ((smoothModuleRealSections (M := M) I).mapHomologicalComplex (.up ℕ)).obj K ≅
      ((NativeModuleSheaves.nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex
        (.up ℕ)).obj
          (((smoothModuleRealForget (M := M) I).mapHomologicalComplex (.up ℕ)).obj K) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => (e.app (K.X n)).symm)
      (by intro i j hij; exact (e.inv.naturality (K.d i j)).symm)
  exact t ≪≫ ((NativeModuleSheaves.nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex
    (.up ℕ)).mapIso (smoothModuleGodementRealComplexIso I A)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
