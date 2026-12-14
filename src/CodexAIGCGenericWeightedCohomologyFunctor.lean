import CodexAIGCGenericFilteredQuasiIsoCohomologyStrictness
import CodexAIGCComparisonCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

def weightedCohomologyFunctor (n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat K :=
  forget ⋙ Comparison.BoundedCochain.cohomologyFunctor (ModuleCat K) n

theorem weightedCohomologyFunctor_map {C D : BoundedWeightedCochain K}
    (g : C ⟶ D) (n : ℤ) :
    (weightedCohomologyFunctor n).map g = ModuleCat.ofHom (g.cohomologyLinear n) := by
  apply ModuleCat.hom_ext
  exact (g.cohomologyLinear_eq_homologyMap n).symm

theorem filteredQuasiIso_inverted_weightedCohomology (n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (weightedCohomologyFunctor n) := by
  intro C D g hg
  have hq : Comparison.BoundedCochain.quasiIso (ModuleCat K) (forget.map g) :=
    unfiltered_quasiIso_of_filtered g hg
  exact Comparison.BoundedCochain.quasiIso_inverted_cohomology (ModuleCat K) n
    (forget.map g) hq

end CodexAIGC.MixedHodge.BoundedWeightedCochain