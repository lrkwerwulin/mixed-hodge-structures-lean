import CodexAIGCSmoothModuleRealForgetExact
import CodexAIGCSmoothModuleRealGodementComparison
import CodexAIGCNativeGodementQuotientFunctor

/-! The module Godement quotient is the actual categorical cokernel of
its genuine germ unit. Its real image is canonically the real cokernel.
The canonical comparison with the native real Godement quotient is induced
by the proved unit square, without postulating quotient compatibility. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def smoothModuleGodementQuotient
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I) :=
  cokernel (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)

def smoothModuleGodementQuotientProjection
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A ⟶
      smoothModuleGodementQuotient I A :=
  cokernel.π (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)

def smoothModuleGodementQuotientRealIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleRealForget (M := M) I).obj (smoothModuleGodementQuotient I A) ≅
      cokernel ((smoothModuleRealForget (M := M) I).map
        (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)) :=
  smoothModuleRealForgetCokernelIso I _

def smoothModuleGodementNativeQuotientMap
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleRealForget (M := M) I).obj (smoothModuleGodementQuotient I A) ⟶
      (NativeGodement.quotientFunctor ℝ (TopCat.of M)).obj
        ((smoothModuleRealForget (M := M) I).obj A) :=
  (smoothModuleGodementQuotientRealIso I A).hom ≫
    cokernel.desc _
      (smoothModuleRealGodementComparison I A ≫
        (NativeGodement.quotientProjection ℝ (TopCat.of M)).app
          ((smoothModuleRealForget (M := M) I).obj A)) (by
        rw [← Category.assoc, smoothModuleRealGodementComparison_unit]
        exact NatTrans.congr_app
          (cokernel.condition (NativeGodement.augmentation ℝ (TopCat.of M))) _)

omit [IsManifold I ∞ M] in
@[reassoc] lemma smoothModuleGodementNativeQuotientMap_projection
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleRealForget (M := M) I).map (smoothModuleGodementQuotientProjection I A) ≫
      smoothModuleGodementNativeQuotientMap I A =
        smoothModuleRealGodementComparison I A ≫
          (NativeGodement.quotientProjection ℝ (TopCat.of M)).app
            ((smoothModuleRealForget (M := M) I).obj A) := by
  let u := (smoothModuleRealForget (M := M) I).map
    (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)
  let g := smoothModuleRealGodementComparison I A ≫
    (NativeGodement.quotientProjection ℝ (TopCat.of M)).app
      ((smoothModuleRealForget (M := M) I).obj A)
  have hg : u ≫ g = 0 := by
    dsimp only [u,g]
    rw [← Category.assoc, smoothModuleRealGodementComparison_unit]
    exact NatTrans.congr_app
      (cokernel.condition (NativeGodement.augmentation ℝ (TopCat.of M))) _
  let d := cokernel.desc u g hg
  change ((smoothModuleRealForget (M := M) I).map
      (cokernel.π (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)) ≫
    (smoothModuleRealForgetCokernelIso I
      (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)).hom) ≫ d = g
  exact (congrArg (fun t => t ≫ d)
    (smoothModuleRealForgetCokernelIso_projection I
      (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A))).trans
    (cokernel.π_desc u g hg)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

