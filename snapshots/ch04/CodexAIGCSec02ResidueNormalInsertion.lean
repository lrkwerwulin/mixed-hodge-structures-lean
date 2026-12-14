import CodexAIGCRightWedgeAlternatize
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.Sec02ResidueNormalInsertion

open ContinuousAlternatingMap ComplexAlternatingWedge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Multiply on the left by a one-form, expressed using the existing
right-wedge operation on local logarithmic expressions. -/
def prepend {p : ℕ} (l : E →L[ℂ] ℂ) (a : Alt p E) : Alt (p + 1) E :=
  (-1 : ℂ)^p • wedge a (RightWedgeAlternatize.one l)

theorem prepend_eq {p : ℕ} (l : E →L[ℂ] ℂ) (a : Alt p E) :
    prepend l a = alternatizeUncurryFin (l.smulRight a) := by
  rw [prepend, RightWedgeAlternatize.wedge_eq, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem prepend_apply_cons {p : ℕ} (l : E →L[ℂ] ℂ) (a : Alt p E)
    (n : E) (v : Fin p → E) (hv : ∀ j, l (v j) = 0) :
    prepend l a (Fin.cons n v) = l n * a v := by
  let u : Fin (p + 1) → E := Fin.cons n v
  change prepend l a u = l n * a v
  rw [prepend_eq, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have hzero : (∑ i : Fin p, (-1 : ℤ)^i.succ.val •
      (l.smulRight a) (u i.succ) (i.succ.removeNth u)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (-1 : ℤ)^i.succ.val • (l (v i) * a (i.succ.removeNth u)) = 0
    rw [hv, zero_mul, smul_zero]
  rw [hzero, add_zero]
  simp only [u, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul] <;> rfl

private theorem cast_apply {p q : ℕ} (h : p = q) (a : Alt p E) (v : Fin q → E) :
    (cast (congrArg (fun n => Alt n E) h) a) v = a (v ∘ Fin.cast h) := by
  cases h
  rfl

/-- Insert the indexed one-forms on the left in their given order. -/
def prependAll {q : ℕ} (a : Alt q E) : ∀ {m : ℕ}, (Fin m → E →L[ℂ] ℂ) → Alt (m + q) E
  | 0, _ => cast (congrArg (fun n => Alt n E) (Nat.zero_add q).symm) a
  | m + 1, L => cast (congrArg (fun n => Alt n E) (Nat.succ_add m q).symm)
      (prepend (L 0) (prependAll a (Fin.tail L)))

set_option maxHeartbeats 430000 in
/-- With independent normal covectors vanishing on the tangent slots,
ordered left contraction of the insertion recovers the tangent form. -/
theorem prependAll_apply_append {m q : ℕ} (a : Alt q E)
    (L : Fin m → E →L[ℂ] ℂ) (n : Fin m → E) (v : Fin q → E)
    (hn : ∀ i j, i ≠ j → L i (n j) = 0) (hv : ∀ i j, L i (v j) = 0) :
    prependAll a L (Fin.append n v) = (∏ i, L i (n i)) * a v := by
  induction m with
  | zero =>
    rw [prependAll, cast_apply (Nat.zero_add q).symm]
    rw [Fin.append_left_nil n v rfl]
    have ht : (v ∘ Fin.cast (Nat.zero_add q)) ∘ Fin.cast (Nat.zero_add q).symm = v := by
      funext j
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [ht, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  | succ m ih =>
    rw [prependAll, cast_apply (Nat.succ_add m q).symm]
    have ht : Fin.append n v ∘ Fin.cast (Nat.succ_add m q).symm =
        Fin.cons (n 0) (Fin.append (Fin.tail n) v) := by
      calc
        _ = Fin.append (Fin.cons (n 0) (Fin.tail n)) v ∘ Fin.cast (Nat.succ_add m q).symm :=
          congrArg (fun t => Fin.append t v ∘ Fin.cast (Nat.succ_add m q).symm) (Fin.cons_self_tail n).symm
        _ = _ := by
          rw [Fin.append_cons]
          funext j
          simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [ht]
    have h0 (i : Fin (m + q)) : L 0 (Fin.append (Fin.tail n) v i) = 0 := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact hn 0 j.succ (Fin.succ_ne_zero j).symm
      · rw [Fin.append_right]
        exact hv 0 j
    rw [prepend_apply_cons _ _ _ _ h0,
      ih (Fin.tail L) (Fin.tail n) (fun i j h => hn i.succ j.succ (fun he => h (Fin.succ_injective _ he)))
        (fun i j => hv i.succ j), Fin.prod_univ_succ, mul_assoc] <;> rfl

#print axioms prepend_apply_cons
#print axioms prependAll_apply_append

end CodexAIGC.Sec02ResidueNormalInsertion
