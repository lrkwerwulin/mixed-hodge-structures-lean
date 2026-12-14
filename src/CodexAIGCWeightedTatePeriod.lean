import CodexAIGCTatePeriodAction
import CodexAIGCBoundedWeightedCochain

/-! Prepared, unverified: literal period multiplication is an actual filtered
complex isomorphism; its filtered-QI property is derived from that isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory

def periodIso (D : BoundedWeightedCochain ℂ) (k : ℤ) : D ≅ D where
  hom := {
    chainMap := (TatePeriodAction.complexIso D.weighted.complex k).hom
    weight_preserves := by
      intro i a
      rintro y ⟨x,hx,rfl⟩
      exact ((D.weighted.weight i).step a).smul_mem (TateComplexLattice.period k) hx }
  inv := {
    chainMap := (TatePeriodAction.complexIso D.weighted.complex k).inv
    weight_preserves := by
      intro i a
      rintro y ⟨x,hx,rfl⟩
      exact ((D.weighted.weight i).step a).smul_mem (TateComplexLattice.period (-k)) hx }
  hom_inv_id := by
    apply WeightedCochainComplex.Map.ext
    exact (TatePeriodAction.complexIso D.weighted.complex k).hom_inv_id
  inv_hom_id := by
    apply WeightedCochainComplex.Map.ext
    exact (TatePeriodAction.complexIso D.weighted.complex k).inv_hom_id

variable {K : Type} [Field K] {C D : BoundedWeightedCochain K}
theorem filteredQuasiIso_of_isIso (f : C ⟶ D) [IsIso f] : filteredQuasiIso f := by
  intro a
  change QuasiIso ((gradedFunctor a ⋙ Comparison.BoundedCochain.forget (ModuleCat K)).map f)
  infer_instance

end CodexAIGC.MixedHodge.BoundedWeightedCochain