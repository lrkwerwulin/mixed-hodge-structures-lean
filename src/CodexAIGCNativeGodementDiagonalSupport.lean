import CodexAIGCNativeGodementIntegerTotal
import Mathlib.Data.Int.Interval

/-! Prepared and unverified: for an actual bounded-below sheaf complex,
the actual integer Godement bicomplex has only finitely many nonzero
objects on each total-degree diagonal. This is finiteness of diagonal
support, not finite dimensionality of the sheaf terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits CochainComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def diagonalNonzeroSupport (K : CochainComplex (SheafCategory R X) ℤ) (n : ℤ) :
    Set (ℤ × ℤ) :=
  {ij | ij.1 + ij.2 = n ∧
    ¬ IsZero ((((integerBicomplexFunctor R X).obj K).X ij.1).X ij.2)}

theorem diagonalNonzeroSupport_subset
    (K : CochainComplex (SheafCategory R X) ℤ) (N n : ℤ) [K.IsStrictlyGE N] :
    diagonalNonzeroSupport R X K n ⊆
      (↑((Finset.Icc N n).product (Finset.Icc 0 (n-N))) : Set (ℤ × ℤ)) := by
  rintro ⟨i,j⟩ ⟨heq, hnz⟩
  have hi : N ≤ i := by
    by_contra h
    exact hnz (integerBicomplex_term_isZero_of_horizontal R X K i j
      (K.isZero_of_isStrictlyGE N i (by omega)))
  have hj : 0 ≤ j := by
    by_contra h
    exact hnz (CochainComplex.isZero_of_isStrictlyGE
      (((integerBicomplexFunctor R X).obj K).X i) 0 j (by omega))
  change (i,j) ∈ (Finset.Icc N n).product (Finset.Icc 0 (n-N))
  rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨hi, by omega⟩, hj, by omega⟩

theorem diagonalNonzeroSupport_finite
    (K : CochainComplex (SheafCategory R X) ℤ) (N n : ℤ) [K.IsStrictlyGE N] :
    (diagonalNonzeroSupport R X K n).Finite :=
  (Finset.finite_toSet ((Finset.Icc N n).product (Finset.Icc 0 (n-N)))).subset
    (diagonalNonzeroSupport_subset R X K N n)

end CodexAIGC.MixedHodge.NativeGodement
