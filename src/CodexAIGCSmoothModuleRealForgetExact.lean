import CodexAIGCSmoothModuleRealScalarForget
import CodexAIGCModuleSheafAdditiveColimits
import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Sites.Limits

/-! The genuine real-scalar forgetful functor is exact. Exactness is reflected
by the faithful additive-sheaf forgetful functor; the additive image is the
actual variable-module additive sheaf. This also supplies canonical cokernel
comparisons for transporting a module Godement quotient to its real quotient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def realModuleSheafToAdditive :
    TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of M) ⥤
      TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M) :=
  sheafCompose (Opens.grothendieckTopology (TopCat.of M))
    (forget₂ (ModuleCat.{0} ℝ) AddCommGrpCat.{0})

instance smoothModuleRealForget_additive :
    (smoothModuleRealForget (M := M) I).Additive where
  map_add := by intro A B f g; rfl

instance realModuleSheafToAdditive_additive :
    (realModuleSheafToAdditive (M := M)).Additive where
  map_add := by intro A B f g; rfl

instance realModuleSheafToAdditive_faithful :
    (realModuleSheafToAdditive (M := M)).Faithful where
  map_injective := by
    intro A B f g h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun t => t.hom.app U x) h

instance smoothModuleToAdditive_additive :
    (SheafOfModules.toSheaf.{0} (smoothFunctionRingSheaf (M := M) I)).Additive where
  map_add := by intro A B f g; rfl

instance smoothModuleToAdditive_preservesHomology :
    (SheafOfModules.toSheaf.{0} (smoothFunctionRingSheaf (M := M) I)).PreservesHomology := by
  letI : (SheafOfModules.toSheaf.{0} (smoothFunctionRingSheaf (M := M) I)).PreservesEpimorphisms :=
    moduleSheafToAdditive_preservesEpis (smoothFunctionRingSheaf (M := M) I)
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

omit [IsManifold I ∞ M] in
lemma smoothModuleRealForget_comp_additive :
    smoothModuleRealForget I ⋙ realModuleSheafToAdditive (M := M) =
      SheafOfModules.toSheaf.{0} (smoothFunctionRingSheaf (M := M) I) := rfl

instance smoothModuleRealForget_preservesHomology :
    (smoothModuleRealForget (M := M) I).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply Functor.reflects_exact_of_faithful
    (realModuleSheafToAdditive (M := M))
  change (S.map (SheafOfModules.toSheaf.{0} (smoothFunctionRingSheaf (M := M) I))).Exact
  exact hS.map _

instance smoothModuleRealForget_preservesCokernel
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)} (f : A ⟶ B) :
    PreservesColimit (parallelPair f 0) (smoothModuleRealForget (M := M) I) :=
  Functor.PreservesHomology.preservesCokernel (smoothModuleRealForget (M := M) I) f

def smoothModuleRealForgetCokernelIso
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)} (f : A ⟶ B) :
    (smoothModuleRealForget (M := M) I).obj (cokernel f) ≅
      cokernel ((smoothModuleRealForget (M := M) I).map f) :=
  PreservesCokernel.iso (smoothModuleRealForget (M := M) I) f

omit [IsManifold I ∞ M] in
@[reassoc] lemma smoothModuleRealForgetCokernelIso_projection
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)} (f : A ⟶ B) :
    (smoothModuleRealForget (M := M) I).map (cokernel.π f) ≫
      (smoothModuleRealForgetCokernelIso I f).hom =
        cokernel.π ((smoothModuleRealForget (M := M) I).map f) :=
  PreservesCokernel.π_iso_hom (smoothModuleRealForget (M := M) I) f

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

