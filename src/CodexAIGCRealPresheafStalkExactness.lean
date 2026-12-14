import CodexAIGCPresheafStalkIsoNeighborhoodBasis
import CodexAIGCComplexCohomologyFunctor
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.Abelian

/-! The actual real presheaf stalk functor is exact: neighborhoods are
filtered and ModuleCat has exact filtered colimits. No exactness input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M : Type} [TopologicalSpace M]

instance realPresheafStalk_preservesFiniteLimits (x : M) :
    PreservesFiniteLimits
      (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x) := by
  dsimp only [TopCat.Presheaf.stalkFunctor]
  letI : PreservesLimits ((Functor.whiskeringLeft (OpenNhds (X := TopCat.of M) x)ᵒᵖ (Opens M)ᵒᵖ (ModuleCat ℝ)).obj (OpenNhds.inclusion (X := TopCat.of M) x).op) := inferInstance
  exact comp_preservesFiniteLimits _ _

instance realPresheafStalk_preservesHomology (x : M) :
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

def realPresheafStalkHomologyIso (x : M)
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ) (n : ℕ) :
    (((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).mapHomologicalComplex
      (.up ℕ)).obj C).homology n ≅
      (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).obj (C.homology n) :=
  mappedCohomologyIso _ C n

end CodexAIGC.MixedHodge.SmoothSingular



