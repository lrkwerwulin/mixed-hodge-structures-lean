import CodexAIGCModuleSheafAdditiveColimits
import CodexAIGCSmoothModulePartitionLift
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Abelian.Exact

/-! Actual categorical epimorphisms of smooth-function module sheaves
provide local lifts, and a genuine smooth partition gives global lifts.
Thus the native module-valued global-section functor is exact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothModule_epi_has_local_lifts
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)}
    (f : A ⟶ B) [Epi f] (y : B.val.obj (op (⊤ : Opens M))) (x : M) :
    ∃ U : Opens M, x ∈ U ∧ ∃ s : A.val.obj (op U),
      f.val.app (op U) s = B.val.map (homOfLE (le_top : U ≤ ⊤)).op y := by
  let g := (SheafOfModules.toSheaf.{0} (smoothFunctionRingSheaf I)).map f
  haveI : Sheaf.IsLocallySurjective g := moduleSheaf_epi_locallySurjective _ f
  have hc := Presheaf.imageSieve_mem (Opens.grothendieckTopology (TopCat.of M)) g.hom y
  obtain ⟨U,i,⟨s,hs⟩,hx⟩ := hc x (Set.mem_univ x)
  refine ⟨U,hx,s,?_⟩
  change f.val.app (op U) s = B.val.map (homOfLE (le_top : U ≤ ⊤)).op y
  have he : i = homOfLE (le_top : U ≤ ⊤) := Subsingleton.elim _ _
  subst i
  exact hs

theorem smoothModule_epi_global_surjective
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)}
    (f : A ⟶ B) [Epi f] : Function.Surjective (f.val.app (op (⊤ : Opens M))) :=
  global_sections_surjective_of_local_lifts I f (smoothModule_epi_has_local_lifts I f)

def smoothModuleGlobalSections :
    SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I) ⥤
      ModuleCat ((smoothFunctionRingSheaf I).obj.obj (op (⊤ : Opens M))) :=
  SheafOfModules.evaluation (smoothFunctionRingSheaf I) (op ⊤)

instance smoothModuleGlobalSections_additive :
    (smoothModuleGlobalSections (M := M) I).Additive where
  map_add := by intro A B f g; rfl

instance smoothModuleGlobalSections_preservesFiniteLimits :
    PreservesFiniteLimits (smoothModuleGlobalSections (M := M) I) := by
  dsimp only [smoothModuleGlobalSections]
  infer_instance

instance smoothModuleGlobalSections_preservesEpis :
    (smoothModuleGlobalSections (M := M) I).PreservesEpimorphisms where
  preserves {A B} f hf := by
    letI := hf
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact smoothModule_epi_global_surjective I f

instance smoothModuleGlobalSections_preservesHomology :
    (smoothModuleGlobalSections (M := M) I).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
