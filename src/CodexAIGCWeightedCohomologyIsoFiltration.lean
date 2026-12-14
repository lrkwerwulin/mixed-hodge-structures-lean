import CodexAIGCGenericWeightedCohomologyFunctor
import CodexAIGCWeightedTateReindex

/-! Prepared: actual weighted chain isomorphisms preserve the induced weight
filtration in both directions. No cohomology strictness is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K]

theorem cohomologyWeight_comap_iso {C D : BoundedWeightedCochain K}
    (e : C ≅ D) (n a : ℤ) :
    (C.weighted.cohomologyWeight n).step a =
      ((D.weighted.cohomologyWeight n).step a).comap
        (((weightedCohomologyFunctor n).mapIso e).toLinearEquiv.toLinearMap) := by
  let E := ((weightedCohomologyFunctor n).mapIso e).toLinearEquiv
  have hhom := e.hom.cohomologyLinear_preserves_weight n a
  have hinv := e.inv.cohomologyLinear_preserves_weight n a
  rw [e.hom.cohomologyLinear_eq_homologyMap n] at hhom
  rw [e.inv.cohomologyLinear_eq_homologyMap n] at hinv
  change ((C.weighted.cohomologyWeight n).step a).map E.toLinearMap ≤
    (D.weighted.cohomologyWeight n).step a at hhom
  change ((D.weighted.cohomologyWeight n).step a).map E.symm.toLinearMap ≤
    (C.weighted.cohomologyWeight n).step a at hinv
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mp hhom
  · intro x hx
    have h := hinv ⟨E x,hx,rfl⟩
    change E.symm (E x) ∈ (C.weighted.cohomologyWeight n).step a at h
    simpa only [LinearEquiv.symm_apply_apply] using h

theorem weightReindex_cohomologyWeight_step (C : BoundedWeightedCochain K)
    (s n a : ℤ) :
    ((C.weightReindex s).weighted.cohomologyWeight n).step a =
      (C.weighted.cohomologyWeight n).step (a+s) := rfl

end CodexAIGC.MixedHodge.BoundedWeightedCochain