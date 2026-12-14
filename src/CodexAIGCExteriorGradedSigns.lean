import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Module

/-! Prepared actual generator graded commutativity, derived from the
exterior algebra quadratic relation. This is a prerequisite for the
normalized Hodge-star square proof, not an assumed sign identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ExteriorGradedSigns
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma generator_mul_ιMulti_swap (x : M) (n : ℕ) (v : Fin n → M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R n v =
      (-1 : R)^n • (ExteriorAlgebra.ιMulti R n v * ExteriorAlgebra.ι R x) := by
  induction n with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    have hs : ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R (v 0) =
        -(ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ι R x) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x (v 0))
    calc
      ExteriorAlgebra.ι R x *
          (ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R n (Matrix.vecTail v)) =
        -(ExteriorAlgebra.ι R (v 0) *
          (ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R n (Matrix.vecTail v))) := by
            rw [← mul_assoc,hs,neg_mul,mul_assoc]
      _ = -(ExteriorAlgebra.ι R (v 0) *
          ((-1 : R)^n •
            (ExteriorAlgebra.ιMulti R n (Matrix.vecTail v) * ExteriorAlgebra.ι R x))) := by
              rw [ih]
      _ = (-1 : R)^(n+1) •
          ((ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R n (Matrix.vecTail v)) *
            ExteriorAlgebra.ι R x) := by
              simp only [pow_succ,mul_smul,neg_smul,one_smul,smul_neg,
                mul_smul_comm,mul_assoc]

lemma ιMulti_mul_swap (m n : ℕ) (v : Fin m → M) (w : Fin n → M) :
    ExteriorAlgebra.ιMulti R m v * ExteriorAlgebra.ιMulti R n w =
      (-1 : R)^(m*n) •
        (ExteriorAlgebra.ιMulti R n w * ExteriorAlgebra.ιMulti R m v) := by
  induction m with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ m ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    calc
      (ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R m (Matrix.vecTail v)) *
          ExteriorAlgebra.ιMulti R n w =
        (-1 : R)^(m*n) •
          (ExteriorAlgebra.ι R (v 0) *
            (ExteriorAlgebra.ιMulti R n w * ExteriorAlgebra.ιMulti R m (Matrix.vecTail v))) := by
              rw [mul_assoc,ih,mul_smul_comm]
      _ = ((-1 : R)^(m*n) * (-1 : R)^n) •
          (ExteriorAlgebra.ιMulti R n w *
            (ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R m (Matrix.vecTail v))) := by
              rw [← mul_assoc,generator_mul_ιMulti_swap,smul_mul_assoc,smul_smul,mul_assoc]
      _ = (-1 : R)^((m+1)*n) •
          (ExteriorAlgebra.ιMulti R n w *
            (ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R m (Matrix.vecTail v))) := by
              rw [Nat.add_mul,one_mul,pow_add]
end CodexAIGC.MixedHodge.ExteriorGradedSigns


