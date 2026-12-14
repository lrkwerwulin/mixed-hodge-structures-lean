import CodexAIGCFieldGradedPolarizable
import CodexAIGCCanonicalRationalization
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ] [IsScalarTower R K ℝ]
  [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower R K ℂ]
  {e : K ≃ₐ[R] R ⊗[ℤ] ℚ} {V : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
/-- Definition 3.1 keeps the original finite coefficient module, including torsion. -/
def RationalizedCoefficientMixedHodgeStructure.IsGradedPolarizable
    (H : RationalizedCoefficientMixedHodgeStructure R K e V) : Prop :=
  H.fieldHodge.IsGradedPolarizable
omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem RationalizedCoefficientMixedHodgeStructure.graded_polarizable_iff
    (H : RationalizedCoefficientMixedHodgeStructure R K e V) :
    H.IsGradedPolarizable ↔ ∀ n : ℤ, Nonempty (FieldPolarization (H.fieldHodge.gradedPure n)) :=
  Iff.rfl
namespace CanonicalRationalization
variable (R : Subring ℝ) [IsNoetherianRing R] [HasField R]
  {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
/-- The literal coefficient field is the actual tensor product R tensor_Z Q. -/
def IsGradedPolarizable (H : MixedHodgeStructure R V) : Prop := H.IsGradedPolarizable
omit [IsNoetherianRing R] in
theorem graded_polarizable_iff (H : MixedHodgeStructure R V) :
    IsGradedPolarizable R H ↔
      ∀ n : ℤ, Nonempty (FieldPolarization (H.fieldHodge.gradedPure n)) := Iff.rfl
end CanonicalRationalization
end CodexAIGC.MixedHodge