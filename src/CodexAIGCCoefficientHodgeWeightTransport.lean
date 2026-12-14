import CodexAIGCCoefficientHodgeTransport

/-! Weight concentration under the actual coefficient-linear transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientHodgeStructure
variable {R V U : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

theorem transportAlong_isWeight (H : CoefficientHodgeStructure R V)
    (e : V ≃ₗ[R] U) {k : ℤ} (hH : H.IsWeight k) :
    (H.transportAlong e).IsWeight k := by
  intro i hi
  change (H.realHodge.component i).map
    (((e.baseChange R ℝ).toLinearMap).baseChange ℂ) = ⊥
  rw [hH i hi,Submodule.map_bot]
end CodexAIGC.MixedHodge.CoefficientHodgeStructure