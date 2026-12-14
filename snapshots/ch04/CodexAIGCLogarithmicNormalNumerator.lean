import CodexAIGCLogarithmicNormalTuple

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CodexAIGC.LogarithmicNormalNumerator

open AlternatingCoordinateExpansion ComplexAlternatingWedge LogarithmicFactorDerivative
  LogarithmicNormalTuple RightWedgeAlternatize

variable {d p : ℕ}

/-- The numerator of an appended logarithmic form uses the ordinary
coordinate differentials in exactly the same order. -/
def appendRegular (a : Form d p) : (m : ℕ) → (Fin m → Fin d) → Form d (p+m)
  | 0, _ => a
  | m+1, J => wedge (p := p+m) (q := 1) (appendRegular a m (Fin.init J))
      (one (ContinuousLinearMap.proj (J (Fin.last m))))

theorem append_eq_scale (a : E d → Form d p) (z : E d) :
    ∀ (m : ℕ) (J : Fin m → Fin d), append a m J z =
      (∏ i, (z (J i))⁻¹) • appendRegular (a z) m J := by
  intro m
  induction m with
  | zero => intro J; simp [append, appendRegular]
  | succ m ih =>
    intro J
    change wedge (p := p+m) (q := 1) (append a m (Fin.init J) z) (covector (J (Fin.last m)) z) =
      (∏ i, (z (J i))⁻¹) • wedge (p := p+m) (q := 1) (appendRegular (a z) m (Fin.init J))
        (one (ContinuousLinearMap.proj (J (Fin.last m))))
    rw [ih (Fin.init J), covector, wedge_smul_left,
      wedge_smul_right, smul_smul, Fin.prod_univ_castSucc (fun i : Fin (m+1) => (z (J i))⁻¹)]
    rfl

theorem prod_smul (a : E d → Form d p) (z : E d) (m : ℕ) (J : Fin m → Fin d)
    (h : ∀ i, z (J i) ≠ 0) :
    (∏ i, z (J i)) • append a m J z = appendRegular (a z) m J := by
  rw [append_eq_scale, smul_smul, Finset.prod_inv_distrib]
  have hn : (∏ i, z (J i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => h i)
  rw [mul_inv_cancel₀ hn, one_smul]

/-- Using a common denominator leaves one ordinary coordinate factor for
each branch that was absent from the original logarithmic term. -/
theorem clear_within (a : E d → Form d p) (z : E d) (m : ℕ) (J : Fin m → Fin d)
    (hJ : Function.Injective J) (K : Finset (Fin d)) (hK : Finset.univ.image J ⊆ K)
    (hn : ∀ i, z (J i) ≠ 0) :
    (∏ i ∈ K, z i) • append a m J z =
      (∏ i ∈ K \ Finset.univ.image J, z i) • appendRegular (a z) m J := by
  have hprod : (∏ i ∈ Finset.univ.image J, z i) = ∏ i, z (J i) :=
    Finset.prod_image (fun i _ j _ e => hJ e)
  rw [← Finset.prod_sdiff hK (f := z), hprod, mul_smul, prod_smul a z m J hn]

theorem regular_evaluate (a : Form d p) (v : Fin p → E d)
    (m : ℕ) (J : Fin m → Fin d) (hJ : Function.Injective J) (hv : ∀ i j, v i (J j) = 0) :
    appendRegular a m J (extendTuple v m J) = a v := by
  have h := LogarithmicNormalTuple.evaluate (fun _ => a) (fun _ => 1) v m J hJ hv
  simpa only [append_eq_scale, inv_one, Finset.prod_const_one, one_smul, one_mul] using h

/-- Clearing the specified denominators and inserting their normal vectors
recovers the coefficient evaluated on the tangent tuple. -/
theorem recover_coefficient (a : E d → Form d p) (z : E d) (v : Fin p → E d)
    (m : ℕ) (J : Fin m → Fin d) (hJ : Function.Injective J) (hv : ∀ i j, v i (J j) = 0)
    (hn : ∀ i, z (J i) ≠ 0) :
    (∏ i, z (J i)) * append a m J z (extendTuple v m J) = a z v := by
  rw [← smul_eq_mul, ← ContinuousAlternatingMap.smul_apply, prod_smul a z m J hn]
  exact regular_evaluate (a z) v m J hJ hv

#print axioms append_eq_scale
#print axioms recover_coefficient
#print axioms clear_within

end CodexAIGC.LogarithmicNormalNumerator
