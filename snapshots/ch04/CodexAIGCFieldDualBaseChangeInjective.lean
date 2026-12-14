import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open scoped TensorProduct

namespace CodexAIGC.FieldDualBaseChange

variable (R S V : Type) [Field R] [Field S] [Algebra R S]
  [AddCommGroup V] [Module R V]

/-- Extension of scalars injects the algebraic dual into the dual of the extended module,
even when the original vector space is infinite-dimensional. -/
theorem injective :
    Function.Injective ((TensorProduct.isBaseChange R (Module.Dual R V) S).lift
      ((TensorProduct.isBaseChange R V S).toDual)) := by
  let f := (TensorProduct.isBaseChange R (Module.Dual R V) S).lift
    ((TensorProduct.isBaseChange R V S).toDual)
  let b := Module.Free.chooseBasis R S
  let e := TensorProduct.equivFinsuppOfBasisLeft b (N := Module.Dual R V)
  have eval (t : S ⊗[R] Module.Dual R V) (i : Module.Free.ChooseBasisIndex R S) (v : V) :
      b.repr (f t ((1 : S) ⊗ₜ[R] v)) i = (e t i) v := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s φ =>
      have h : s ⊗ₜ[R] φ = s • ((1 : S) ⊗ₜ[R] φ) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hval : f ((1 : S) ⊗ₜ[R] φ) ((1 : S) ⊗ₜ[R] v) =
          algebraMap R S (φ v) := by
        change (TensorProduct.isBaseChange R (Module.Dual R V) S).lift
          ((TensorProduct.isBaseChange R V S).toDual)
          (TensorProduct.mk R S (Module.Dual R V) 1 φ) (TensorProduct.mk R S V 1 v) = _
        rw [IsBaseChange.lift_eq, IsBaseChange.toDual_comp_apply]
      rw [show e (s ⊗ₜ[R] φ) i = b.repr s i • φ from
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply b s φ i, h, map_smul]
      change b.repr (s * (f ((1 : S) ⊗ₜ[R] φ) ((1 : S) ⊗ₜ[R] v))) i =
        b.repr s i * φ v
      rw [hval, mul_comm s, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    | add a c ha hc =>
      simp only [map_add, LinearMap.add_apply, Finsupp.add_apply]
      rw [ha, hc]
  intro x y h
  apply e.injective
  ext i v
  exact (eval x i v).symm.trans ((congrArg (fun g => b.repr (g ((1 : S) ⊗ₜ[R] v)) i) h).trans
    (eval y i v))

end CodexAIGC.FieldDualBaseChange

#print axioms CodexAIGC.FieldDualBaseChange.injective
