import CodexAIGCCoefficientCohomologyDictionarySquare
import CodexAIGCNativeTateGradedFilteredMaps

/-! Prepared, unverified: native Tate graded Hn dictionary, including the
inverse literal period. Its exact F shift is derived for every index. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedNativeBifilteredCochain
open CategoryTheory

def tateGradedCohomologyPeriodEquiv (D : BoundedNativeBifilteredCochain) (k a n : ℤ) :
    (((D.tateReindex k).nativeGraded a).complex.homology n) ≃ₗ[ℂ]
      ((D.nativeGraded (a+2*k)).complex.homology n) :=
  (TatePeriodAction.equiv (((D.tateReindex k).nativeGraded a).complex.homology n) k).symm.trans
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n).mapIso
      (D.bifiltered.tateReindexGradedIso k a)).toLinearEquiv

theorem tateGradedCohomologyPeriodEquiv_hodge (D : BoundedNativeBifilteredCochain)
    (k a n p : ℤ) :
    ((((D.tateReindex k).nativeGraded a).cohomologyFiltration n).step p).map
      (D.tateGradedCohomologyPeriodEquiv k a n).toLinearMap =
    ((D.nativeGraded (a+2*k)).cohomologyFiltration n).step (p+k) := by
  let E := TatePeriodAction.equiv (((D.tateReindex k).nativeGraded a).complex.homology n) k
  let P := (((D.tateReindex k).nativeGraded a).cohomologyFiltration n).step p
  have hp : P.map E.symm.toLinearMap = P :=
    (Submodule.map_symm_eq_iff E).mpr (TatePeriodAction.map_submodule _ k P)
  change P.map ((HomologicalComplex.homologyMap (D.bifiltered.tateReindexGradedIso k a).hom n).hom.comp
    E.symm.toLinearMap) = _
  rw [Submodule.map_comp,hp]
  exact D.tateGraded_cohomologyFiltration_map k a n p

end CodexAIGC.MixedHodge.BoundedNativeBifilteredCochain
