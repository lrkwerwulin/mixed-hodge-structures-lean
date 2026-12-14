import CodexAIGCCochainDirectSumCanonical
import CodexAIGCGenericHomologyComparison
import CodexAIGCDirectSumGradedFiltration

/-! Canonical cycle representatives for the direct-sum cohomology comparison.
The auxiliary zero weight filtration has no effect on these cycle or cohomology maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory
open scoped DirectSum
variable {K : Type u} [Field K] {I : Type u} [DecidableEq I]

def zeroWeighted (C : CochainComplex (ModuleCat.{u} K) ℤ) : WeightedCochainComplex.{u} K where
  complex := C
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases ha : a<0 <;> simp [IncreasingFiltration.concentrated, ha]

variable (C : I → CochainComplex (ModuleCat.{u} K) ℤ)

theorem sumCycles_eq (n : ℤ) :
    (zeroWeighted (complex C)).cochainCycles n =
      directSumSubspace (fun i => (zeroWeighted (C i)).cochainCycles n) := by
  change LinearMap.ker (DirectSum.lmap (fun i => ((C i).d n (n+1)).hom)) =
    LinearMap.range (DirectSum.lmap
      (fun i => (LinearMap.ker ((C i).d n (n+1)).hom).subtype))
  rw [DirectSum.ker_lmap, DirectSum.range_lmap]
  simp only [Submodule.range_subtype]

def sumCyclesEquiv (n : ℤ) :
    (⨁ i, (zeroWeighted (C i)).cochainCycles n) ≃ₗ[K]
      (zeroWeighted (complex C)).cochainCycles n :=
  (directSumNumeratorEquiv (fun i => (zeroWeighted (C i)).cochainCycles n)).trans
    (LinearEquiv.ofEq _ _ (sumCycles_eq C n).symm)

@[simp] theorem sumCyclesEquiv_coe (n : ℤ)
    (x : ⨁ i, (zeroWeighted (C i)).cochainCycles n) :
    (sumCyclesEquiv C n x).val =
      DirectSum.lmap (fun i => ((zeroWeighted (C i)).cochainCycles n).subtype) x := rfl

def weightedInclusion (i : I) :
    WeightedCochainComplex.Map (zeroWeighted (C i)) (zeroWeighted (complex C)) where
  chainMap := inclusion C i
  weight_preserves := by
    intro n a
    by_cases ha : a<0 <;> simp [zeroWeighted, IncreasingFiltration.concentrated, ha]

theorem sumCyclesEquiv_lof (n : ℤ) (i : I)
    (x : (zeroWeighted (C i)).cochainCycles n) :
    sumCyclesEquiv C n (DirectSum.lof K I
      (fun j => (zeroWeighted (C j)).cochainCycles n) i x) =
      (weightedInclusion C i).cochainCyclesLinear n x := by
  apply Subtype.ext
  simp only [sumCyclesEquiv_coe, DirectSum.lmap_lof]
  rfl

theorem cohomologyProjection_sum (n : ℤ) :
    (cohomologyLinearEquiv C n).toLinearMap.comp
      (DirectSum.lmap (fun i => (zeroWeighted (C i)).cohomologyProjection n)) =
      ((zeroWeighted (complex C)).cohomologyProjection n).comp
        (sumCyclesEquiv C n).toLinearMap := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof, LinearEquiv.coe_coe,
    cohomologyLinearEquiv_lof]
  have hp := (weightedInclusion C i).cohomologyLinear_projection n
  rw [(weightedInclusion C i).cohomologyLinear_eq_homologyMap n] at hp
  change (HomologicalComplex.homologyMap (inclusion C i) n).hom
      ((zeroWeighted (C i)).cohomologyProjection n x) =
    (zeroWeighted (complex C)).cohomologyProjection n
      (sumCyclesEquiv C n (DirectSum.lof K I
        (fun j => (zeroWeighted (C j)).cochainCycles n) i x))
  rw [sumCyclesEquiv_lof]
  exact LinearMap.congr_fun hp x

end CodexAIGC.MixedHodge.CochainDirectSum
