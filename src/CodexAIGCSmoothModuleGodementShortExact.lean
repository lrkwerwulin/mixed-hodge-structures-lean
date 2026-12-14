import CodexAIGCSmoothModuleGodementQuotientIso
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The genuine module germ unit is monic, as detected by the faithful
real-scalar forgetful functor and the canonical native Godement unit square.
Its actual categorical cokernel therefore gives a short exact sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

instance smoothModuleRealForget_faithful :
    (smoothModuleRealForget (M := M) I).Faithful := by
  haveI : (smoothModuleRealForget (M := M) I ⋙
      realModuleSheafToAdditive (M := M)).Faithful := by
    change (SheafOfModules.toSheaf.{0} (smoothFunctionRingSheaf (M := M) I)).Faithful
    infer_instance
  exact Functor.Faithful.of_comp (smoothModuleRealForget (M := M) I)
    (realModuleSheafToAdditive (M := M))

instance smoothModuleGodementUnit_mono
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    Mono (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A) := by
  haveI : Mono ((smoothModuleRealForget (M := M) I).map
      (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A) ≫
        smoothModuleRealGodementComparison I A) := by
    rw [smoothModuleRealGodementComparison_unit]
    exact NativeGodement.augmentation_app_mono ℝ (TopCat.of M) _
  haveI : Mono ((smoothModuleRealForget (M := M) I).map
      (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)) :=
    mono_of_mono _ (smoothModuleRealGodementComparison I A)
  exact Functor.mono_of_mono_map (smoothModuleRealForget (M := M) I) inferInstance

def smoothModuleGodementShortComplex
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    ShortComplex (SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :=
  ShortComplex.mk (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)
    (smoothModuleGodementQuotientProjection I A)
    (cokernel.condition (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A))

theorem smoothModuleGodementShortComplex_shortExact
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleGodementShortComplex I A).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := smoothModuleGodementUnit_mono I A
  epi_g := by change Epi (cokernel.π _); infer_instance

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
