import CodexAIGCNormalizedHodgeEulerSupport

/-! Finite alternating cancellation in an ordinary additive Grothendieck group. -/
namespace CodexAIGC.MixedHodge
namespace NormalizedRationalMixedHodgeComplex

/-- Explicit boundary terms in a finite alternating sum. -/
theorem alternatingSum_telescope {A : Type*} [AddCommGroup A]
    (T C B : ℕ → A) (h : ∀ j, T j = C j + B j + B (j+1)) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • T j) =
      (∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • C j) + B 0 -
        ((-1 : ℤ)^N) • B N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, h N]
    simp only [smul_add, pow_succ, mul_neg_one, neg_smul]
    abel

/-- Actual finite cancellation requires both end boundaries to vanish. -/
theorem alternatingSum_eq_of_boundary_zero {A : Type*} [AddCommGroup A]
    (T C B : ℕ → A) (h : ∀ j, T j = C j + B j + B (j+1)) (N : ℕ)
    (hzero : B 0=0) (hend : B N=0) :
    (∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • T j) =
      ∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • C j := by
  rw [alternatingSum_telescope T C B h N, hzero, hend]
  simp

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge

