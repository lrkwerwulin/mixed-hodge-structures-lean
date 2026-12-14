import CodexAIGCLinearGroupRepresentationOperations
import CodexAIGCSl2PolynomialGroupAction
import CodexAIGCSl2PolynomialMultiplicityLieDecomposition

/-! An actual SL2 group action through the actual polynomial tensor-
multiplicity coordinates of a finite-dimensional real Lie representation.
Matching its derivative with the given Lie action is a separate theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open scoped TensorProduct DirectSum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

local instance (m : ℕ) : AddCommGroup (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (AddCommGroup (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))
local instance (m : ℕ) : Module ℝ (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (Module ℝ (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))

def bookPolynomialMultiplicityGroupRepresentation :
    PolynomialModel.RealSl2Group →* Module.End ℝ (⨁ m : ℕ, polynomialMultiplicity (V := V) m) :=
  LinearGroupRepresentation.directSum (fun m : ℕ =>
    LinearGroupRepresentation.tensorTrivial
      (B := TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m))
      (PolynomialModel.homogeneousGroupRepresentation m))

def bookPolynomialGroupRepresentation : PolynomialModel.RealSl2Group →* Module.End ℝ V :=
  LinearGroupRepresentation.transport (K := ℝ)
    (A := ⨁ m : ℕ, polynomialMultiplicity (V := V) m) (B := V)
    (bookPolynomialMultiplicityDecompositionEquiv (V := V))
    (bookPolynomialMultiplicityGroupRepresentation (V := V))

theorem bookPolynomialGroupRepresentation_multiplicity
    (g : PolynomialModel.RealSl2Group) (m : ℕ)
    (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    bookPolynomialGroupRepresentation (V := V) g
      (polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)) =
      polynomialMultiplicityMap (V := V) m
        ((PolynomialModel.homogeneousGroupRepresentation m g p) ⊗ₜ[ℝ] v) := by
  change LinearGroupRepresentation.transport (K := ℝ)
      (A := ⨁ r : ℕ, polynomialMultiplicity (V := V) r) (B := V)
      (bookPolynomialMultiplicityDecompositionEquiv (V := V))
      (bookPolynomialMultiplicityGroupRepresentation (V := V)) g
      (bookPolynomialMultiplicityDecompositionEquiv (V := V)
        (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m (p ⊗ₜ[ℝ] v))) = _
  rw [LinearGroupRepresentation.transport_equivariant]
  change bookPolynomialMultiplicityDecompositionEquiv (V := V)
      (LinearGroupRepresentation.directSum (fun r : ℕ =>
        LinearGroupRepresentation.tensorTrivial
          (B := TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) r))
          (PolynomialModel.homogeneousGroupRepresentation r)) g
        (DirectSum.lof ℝ ℕ (polynomialMultiplicity (V := V)) m (p ⊗ₜ[ℝ] v))) = _
  rw [LinearGroupRepresentation.directSum_lof, LinearGroupRepresentation.tensorTrivial_tmul]
  rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz
