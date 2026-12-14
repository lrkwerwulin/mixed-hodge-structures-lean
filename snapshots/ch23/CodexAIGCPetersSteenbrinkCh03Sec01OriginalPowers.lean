import CodexAIGCPetersSteenbrinkCh03Sec01MixedPowers
import CodexAIGCRationalizedMixedCategories

/-! Example 3.2 on the original coefficient modules. Powers and their
multiplication retain the integral modules, including torsion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R

private instance tensorPower_finite {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    (n : ℕ) : Module.Finite R (TensorPower R n V) := by
  sorry

private instance symmetricPower_finite {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    (n : ℕ) : Module.Finite R (SymmetricPower R (Fin n) V) := by
  sorry

private instance exteriorPower_finite {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    (n : ℕ) : Module.Finite R (⋀[R]^n V) := by
  sorry

variable (A : RationalizedMixedHodgeCat.{0, 0} R
  (CanonicalRationalization.Carrier R) (CanonicalRationalization.identification R))

/-- The scalar-extension isomorphism is fixed on every pure tensor.
Its images of W and F are the convolution filtrations on L-tensor powers. -/
theorem exists_originalTensorPower (n : ℕ) :
    ∃ (P : CanonicalRationalization.MixedHodgeStructure R (TensorPower R n A.carrier))
      (b : L ⊗[R] TensorPower R n A.carrier ≃ₗ[L] TensorPower L n (L ⊗[R] A.carrier)),
      (∀ v : Fin n → A.carrier,
        b (1 ⊗ₜ[R] PiTensorProduct.tprod R v) =
          PiTensorProduct.tprod L (fun i => 1 ⊗ₜ[R] v i)) ∧
      (∀ m : ℤ, (P.weight.step m).map b.toLinearMap =
        tensorPowerWeight (K := L) (V := L ⊗[R] A.carrier) A.hodge.fieldHodge n m) ∧
      (∀ p : ℤ, (P.fieldHodge.hodge.step p).map (b.toLinearMap.baseChange ℂ) =
        tensorPowerHodgeStep (K := L) (V := L ⊗[R] A.carrier) A.hodge.fieldHodge n p) := by
  sorry

def originalTensorPower (n : ℕ) := Classical.choose (exists_originalTensorPower A n)

/-- The quotient is the actual tensor-to-exterior projection over R. -/
def originalExteriorProjection (n : ℕ) : TensorPower R n A.carrier →ₗ[R] (⋀[R]^n A.carrier) :=
  PiTensorProduct.lift (exteriorPower.ιMulti R n).toMultilinearMap

theorem exists_originalSymmetricPower (n : ℕ) :
    ∃ P : CanonicalRationalization.MixedHodgeStructure R (SymmetricPower R (Fin n) A.carrier),
      (∀ m : ℤ, P.weight.step m = ((originalTensorPower A n).weight.step m).map
        ((SymmetricPower.mk R (Fin n) A.carrier).baseChange L)) ∧
      (∀ p : ℤ, P.fieldHodge.hodge.step p = ((originalTensorPower A n).fieldHodge.hodge.step p).map
        (((SymmetricPower.mk R (Fin n) A.carrier).baseChange L).baseChange ℂ)) := by
  sorry

def originalSymmetricPower (n : ℕ) := Classical.choose (exists_originalSymmetricPower A n)

theorem exists_originalExteriorPower (n : ℕ) :
    ∃ P : CanonicalRationalization.MixedHodgeStructure R (⋀[R]^n A.carrier),
      (∀ m : ℤ, P.weight.step m = ((originalTensorPower A n).weight.step m).map
        ((originalExteriorProjection A n).baseChange L)) ∧
      (∀ p : ℤ, P.fieldHodge.hodge.step p = ((originalTensorPower A n).fieldHodge.hodge.step p).map
        (((originalExteriorProjection A n).baseChange L).baseChange ℂ)) := by
  sorry

def originalExteriorPower (n : ℕ) := Classical.choose (exists_originalExteriorPower A n)

/-- The genuine symmetric product is fixed by concatenation of the
generators on the two symmetric quotients. -/
theorem exists_originalSymmetricMultiplication (n m : ℕ) :
    ∃! μ : (SymmetricPower R (Fin n) A.carrier ⊗[R] SymmetricPower R (Fin m) A.carrier) →ₗ[R]
        SymmetricPower R (Fin (n+m)) A.carrier,
      ∀ (v : Fin n → A.carrier) (w : Fin m → A.carrier),
        μ (SymmetricPower.tprod R v ⊗ₜ[R] SymmetricPower.tprod R w) =
          SymmetricPower.tprod R (Fin.append v w) := by
  sorry

def originalSymmetricMultiplication (n m : ℕ) :=
  Classical.choose (exists_originalSymmetricMultiplication A n m)

theorem exists_originalExteriorMultiplication (n m : ℕ) :
    ∃! μ : ((⋀[R]^n A.carrier) ⊗[R] (⋀[R]^m A.carrier)) →ₗ[R] (⋀[R]^(n+m) A.carrier),
      ∀ (v : Fin n → A.carrier) (w : Fin m → A.carrier),
        μ (exteriorPower.ιMulti R n v ⊗ₜ[R] exteriorPower.ιMulti R m w) =
          exteriorPower.ιMulti R (n+m) (Fin.append v w) := by
  sorry

def originalExteriorMultiplication (n m : ℕ) :=
  Classical.choose (exists_originalExteriorMultiplication A n m)

theorem originalTensorPower_multiplication (n m : ℕ) :
    ∃ u : RationalizedCoefficientMixedHodgeMorphism
      ((originalTensorPower A n).tensor (originalTensorPower A m)) (originalTensorPower A (n+m)),
      u.linear = TensorPower.mulEquiv.toLinearMap := by
  sorry

theorem originalSymmetricPower_multiplication (n m : ℕ) :
    ∃ u : RationalizedCoefficientMixedHodgeMorphism
      ((originalSymmetricPower A n).tensor (originalSymmetricPower A m)) (originalSymmetricPower A (n+m)),
      u.linear = originalSymmetricMultiplication A n m := by
  sorry

theorem originalExteriorPower_multiplication (n m : ℕ) :
    ∃ u : RationalizedCoefficientMixedHodgeMorphism
      ((originalExteriorPower A n).tensor (originalExteriorPower A m)) (originalExteriorPower A (n+m)),
      u.linear = originalExteriorMultiplication A n m := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
