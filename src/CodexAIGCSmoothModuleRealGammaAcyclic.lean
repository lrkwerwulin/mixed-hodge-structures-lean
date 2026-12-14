import CodexAIGCSmoothModuleRealGammaDictionary
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Genuine positive derived real global sections vanish for actual smooth
module sheaves. Exactness comes from partition-of-unity global lifts and
the constructed module Godement resolution, not an acyclicity input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem smoothModuleGodementRealSections_positive_exact
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (((smoothModuleRealSections (M := M) I).mapHomologicalComplex (.up ℕ)).obj
      (smoothModuleGodementResolution I A)).ExactAt (n+1) := by
  have h := smoothModuleGodementGlobalSections_positive_exact I A n
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)] at h ⊢
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  exact h

theorem smoothModuleNativeGodementSections_positive_exact
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    (NativeModuleSheaves.nativeGodementSectionsComplex ℝ (TopCat.of M)
      ((smoothModuleRealForget (M := M) I).obj A)).ExactAt (n+1) :=
  (smoothModuleGodementRealSections_positive_exact I A n).of_iso
    (smoothModuleGodementRealSectionsIso I A)

theorem smoothModuleRealForget_positive_derivedGlobalSections_isZero
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (n : ℕ) :
    IsZero ((NativeModuleSheaves.nativeDerivedGlobalSections ℝ (TopCat.of M) (n+1)).obj
      ((smoothModuleRealForget (M := M) I).obj A)) := by
  have hz := (smoothModuleNativeGodementSections_positive_exact I A n).isZero_homology
  exact hz.of_iso (NativeModuleSheaves.nativeGodementSectionsComputedIso
    ℝ (TopCat.of M) ((smoothModuleRealForget (M := M) I).obj A) (n+1))

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
