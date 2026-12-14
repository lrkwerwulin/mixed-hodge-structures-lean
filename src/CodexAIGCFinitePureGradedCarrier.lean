import CodexAIGCFinitePureGradedAbelian
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.TensorProduct.Pi

noncomputable section
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat
open Complexification

abbrev RationalCarrier (X : FinitePureGradedCat.{u}) := ∀ k : ℤ, (X.piece k).carrier

/-- The full rational product has only finitely many nonzero factors. -/
def carrierFiniteEquiv (X : FinitePureGradedCat.{u}) : RationalCarrier X ≃ₗ[ℚ]
    (∀ k : X.support, (X.piece k).carrier) where
  toFun x k := x k
  invFun x k := if h : k ∈ X.support then x ⟨k,h⟩ else 0
  left_inv x := by
    funext k
    by_cases hk : k ∈ X.support
    · simp [hk]
    · haveI := X.outside_zero k hk
      simp [hk,Subsingleton.elim (x k) 0]
  right_inv x := by funext k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance carrier_finiteDimensional (X : FinitePureGradedCat.{u}) :
    FiniteDimensional ℚ (RationalCarrier X) :=
  FiniteDimensional.of_injective (carrierFiniteEquiv X).toLinearMap (carrierFiniteEquiv X).injective

def carrierEvaluation (X : FinitePureGradedCat.{u}) (k : ℤ) :
    RationalCarrier X →ₗ[ℚ] (X.piece k).carrier := LinearMap.proj k

def carrierSingle (X : FinitePureGradedCat.{u}) (k : ℤ) :
    (X.piece k).carrier →ₗ[ℚ] RationalCarrier X := LinearMap.single ℚ (fun j => (X.piece j).carrier) k

def complexCarrierFiniteEquiv (X : FinitePureGradedCat.{u}) : Carrier (RationalCarrier X) ≃ₗ[ℂ]
    (∀ k : X.support, Carrier (X.piece k).carrier) :=
  ((carrierFiniteEquiv X).baseChange ℚ ℂ _ _).trans
    (TensorProduct.piRight ℚ ℂ ℂ (fun k : X.support => (X.piece k).carrier))

theorem complexCarrierFiniteEquiv_apply (X : FinitePureGradedCat.{u})
    (x : Carrier (RationalCarrier X)) (k : X.support) :
    complexCarrierFiniteEquiv X x k = (carrierEvaluation X k).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx,hy]

theorem complex_evaluations_jointly_injective (X : FinitePureGradedCat.{u})
    (x : Carrier (RationalCarrier X)) (hx : ∀ k, (carrierEvaluation X k).baseChange ℂ x = 0) : x = 0 := by
  apply (complexCarrierFiniteEquiv X).injective
  funext k
  rw [complexCarrierFiniteEquiv_apply,hx]
  rfl

end CodexAIGC.MixedHodge.FinitePureGradedCat

