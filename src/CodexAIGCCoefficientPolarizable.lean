import CodexAIGCCoefficientPolarization

/-! The existence condition in the last sentence of Definition 2.9. -/
namespace CodexAIGC.MixedHodge
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

def CoefficientHodgeStructure.IsPolarizable (H : CoefficientHodgeStructure R V)
    (k : ℤ) (hk : H.IsWeight k) : Prop := Nonempty (CoefficientPolarization H k hk)

theorem CoefficientHodgeStructure.isPolarizable_iff (H : CoefficientHodgeStructure R V)
    (k : ℤ) (hk : H.IsWeight k) :
    H.IsPolarizable k hk ↔ Nonempty (CoefficientPolarization H k hk) := Iff.rfl

end CodexAIGC.MixedHodge
