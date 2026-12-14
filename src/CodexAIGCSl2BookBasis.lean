import CodexAIGCSl2PrimitiveStrings
import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The actual trace-zero two-by-two matrix Lie algebra and the ordered
basis of section 1.2.1. Primitive-string statements are specialized to
actual representations of this Lie algebra, with the book's signs. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

abbrev RealSl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

def ell : RealSl2 := LieAlgebra.SpecialLinear.single 1 0 (by decide) 1

def lambda : RealSl2 := LieAlgebra.SpecialLinear.single 0 1 (by decide) 1

def b : RealSl2 := LieAlgebra.SpecialLinear.singleSubSingle 1 0 1

theorem bookBasis_triple : IsSl2Triple (-b) lambda ell where
  h_ne_zero := by
    intro hz
    have hh := congrArg (fun A : RealSl2 => A.val 0 0) hz
    norm_num [b,LieAlgebra.SpecialLinear.val_singleSubSingle,Matrix.single] at hh
  lie_e_f := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LieAlgebra.SpecialLinear.sl_bracket,ell,lambda,b,
        LieAlgebra.SpecialLinear.val_single,LieAlgebra.SpecialLinear.val_singleSubSingle,
        Ring.lie_def,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single]
  lie_h_e_nsmul := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LieAlgebra.SpecialLinear.sl_bracket,ell,lambda,b,
        LieAlgebra.SpecialLinear.val_single,LieAlgebra.SpecialLinear.val_singleSubSingle,
        Ring.lie_def,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single]
  lie_h_f_nsmul := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LieAlgebra.SpecialLinear.sl_bracket,ell,lambda,b,
        LieAlgebra.SpecialLinear.val_single,LieAlgebra.SpecialLinear.val_singleSubSingle,
        Ring.lie_def,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single]

theorem ell_lambda_commutator : ⁅ell,lambda⁆=b := by
  rw [← lie_skew,bookBasis_triple.lie_e_f,neg_neg]

theorem ell_b_commutator : ⁅ell,b⁆=-(2 • ell) := by
  have h := bookBasis_triple.lie_h_f_nsmul
  rw [neg_lie,neg_inj] at h
  rw [← lie_skew,h]

theorem lambda_b_commutator : ⁅lambda,b⁆=2 • lambda := by
  have h := bookBasis_triple.lie_h_e_nsmul
  rw [neg_lie] at h
  rw [← lie_skew,← h]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

theorem grading_neg_b_apply (w : V) : grading (-b) w=⁅b,w⁆ := by
  change -(⁅-b,w⁆)=⁅b,w⁆
  rw [neg_lie,neg_neg]

def bookPrimitiveVector {w : V} {μ : ℝ} (hw : w ≠ 0)
    (hprim : ⁅lambda,w⁆=0) (hweight : ⁅b,w⁆=μ • w) :
    PrimitiveWeightVector (-b) lambda w μ where
  ne_zero := hw
  primitive := hprim
  weight := (grading_neg_b_apply w).trans hweight

theorem book_lowering_raising_succ {w : V} {μ : ℝ} (hw : w ≠ 0)
    (hprim : ⁅lambda,w⁆=0) (hweight : ⁅b,w⁆=μ • w) (n : ℕ) :
    ⁅lambda,((LieModule.toEnd ℝ RealSl2 V ell)^(n+1)) w⁆ =
      ((n+1:ℝ)*(-μ-(n:ℝ))) • (((LieModule.toEnd ℝ RealSl2 V ell)^n) w) :=
  (bookPrimitiveVector hw hprim hweight).lowering_raising_succ bookBasis_triple n

variable [FiniteDimensional ℝ V]

theorem book_primitive_string_length {w : V} {μ : ℝ} (hw : w ≠ 0)
    (hprim : ⁅lambda,w⁆=0) (hweight : ⁅b,w⁆=μ • w) :
    ∃ m : ℕ,μ=-(m:ℝ) ∧ (((LieModule.toEnd ℝ RealSl2 V ell)^m) w ≠ 0) ∧
      (((LieModule.toEnd ℝ RealSl2 V ell)^(m+1)) w=0) :=
  (bookPrimitiveVector hw hprim hweight).primitive_string_length bookBasis_triple

end CodexAIGC.MixedHodge.Sl2Lefschetz
