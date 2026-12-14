import CodexAIGCFieldPolarization
noncomputable section
namespace CodexAIGC.MixedHodge
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- Definition 3.1 on the actual field-coefficient weight quotients. -/
def FieldMixedHodgeStructure.IsGradedPolarizable (H : FieldMixedHodgeStructure K V) : Prop :=
  ∀ n : ℤ, Nonempty (FieldPolarization (H.gradedPure n))
theorem FieldMixedHodgeStructure.graded_polarizable_iff
    (H : FieldMixedHodgeStructure K V) :
    H.IsGradedPolarizable ↔ ∀ n : ℤ, Nonempty (FieldPolarization (H.gradedPure n)) := Iff.rfl
end CodexAIGC.MixedHodge