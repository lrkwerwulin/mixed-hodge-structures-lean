import Mathlib.LinearAlgebra.TensorPower.Symmetric

noncomputable section
set_option autoImplicit false

open scoped TensorProduct BigOperators

namespace CodexAIGC.SymmetricPowerLift

universe u v w
variable {R ι : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type w} [AddCommMonoid N] [Module R N]

variable (F : MultilinearMap R (fun _ : ι => M) N)
variable (hF : ∀ (σ : Equiv.Perm ι) (a : ι → M), F (fun i => a (σ i)) = F a)

include hF in
private theorem respects (x y : ⨂[R] (_ : ι), M)
    (h : addConGen (SymmetricPower.Rel R ι M) x y) :
    PiTensorProduct.lift F x = PiTensorProduct.lift F y := by
  induction h with
  | of x y h =>
    cases h with
    | perm σ a =>
      simp only [PiTensorProduct.lift.tprod]
      exact (hF σ a).symm
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

/-- A permutation-invariant multilinear map descends to the symmetric tensor power. -/
def lift : SymmetricPower R ι M →ₗ[R] N where
  __ := AddCon.lift _ (PiTensorProduct.lift F).toAddMonoidHom (respects F hF)
  map_smul' r x := by
    refine AddCon.induction_on x ?_
    intro y
    exact (PiTensorProduct.lift F).map_smul r y

@[simp] theorem lift_tprod (a : ι → M) :
    lift F hF (SymmetricPower.tprod R a) = F a := by
  exact PiTensorProduct.lift.tprod a

variable (R ι) (A : Type v) [CommSemiring A] [Algebra R A] [Fintype ι]

/-- Product of the factors in the symmetric tensor power of a commutative algebra. -/
def product : SymmetricPower R ι A →ₗ[R] A :=
  lift (MultilinearMap.mkPiAlgebra R ι A) (fun σ a => Equiv.prod_comp σ a)

@[simp] theorem product_tprod (a : ι → A) :
    product R ι A (SymmetricPower.tprod R a) = ∏ i, a i :=
  lift_tprod _ _ a

end CodexAIGC.SymmetricPowerLift

#print axioms CodexAIGC.SymmetricPowerLift.product_tprod