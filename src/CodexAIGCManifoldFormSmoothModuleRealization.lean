import CodexAIGCManifoldSmoothFunctionFormSheaf
import CodexAIGCSmoothModuleRealGammaAcyclic
import CodexAIGCNativeObjectAcyclicDimensionShift

/-! The actual smooth-function module sheaf of differential forms has the
original real form sheaf as its underlying real sheaf. The comparison is
identity on genuine open-submanifold form sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldFormSmoothModuleRealSectionEquiv (n : ℕ) (U : Opens M) :
    ((smoothModuleRealForget (M := M) I).obj
      (manifoldFormSmoothFunctionSheaf (M := M) I n)).obj.obj (op U) ≃ₗ[ℝ]
        SmoothForm (M := U) I n where
  toFun α := α
  invFun α := α
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r α := by
    apply smoothForm_ext I
    intro x
    rfl

def manifoldFormSmoothModuleRealIso (n : ℕ) :
    (smoothModuleRealForget (M := M) I).obj
        (manifoldFormSmoothFunctionSheaf (M := M) I n) ≅
      manifoldDifferentialFormSheaf (M := M) I n :=
  (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℝ)).preimageIso
    (NatIso.ofComponents
      (fun U => (manifoldFormSmoothModuleRealSectionEquiv I n (unop U)).toModuleIso)
      (by intro U V f; ext α; rfl))

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem manifoldDifferentialFormSheaf_globalSectionsAcyclic (n : ℕ) :
    NativeModuleSheaves.NativeGlobalSectionsAcyclic ℝ (TopCat.of M)
      (manifoldDifferentialFormSheaf (M := M) I n) := by
  intro r
  have hz := smoothModuleRealForget_positive_derivedGlobalSections_isZero I
    (manifoldFormSmoothFunctionSheaf (M := M) I n) r
  exact hz.of_iso
    ((NativeModuleSheaves.nativeDerivedGlobalSections ℝ (TopCat.of M) (r+1)).mapIso
      (manifoldFormSmoothModuleRealIso I n).symm)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
