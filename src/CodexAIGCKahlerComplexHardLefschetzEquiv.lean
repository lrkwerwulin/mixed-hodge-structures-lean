import CodexAIGCKahlerHardLefschetzCovectors
import CodexAIGCExteriorComplexificationBasis

/-! Genuine entire-degree complex Lefschetz equivalence, obtained from the
proved real power equivalence through the actual exterior scalar comparison.
Prepared source. Restriction to Hodge types is not asserted here. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def complexFrameHardLefschetzEquiv (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n) :
    (⋀[ℂ]^k (Carrier M)) ≃ₗ[ℂ] (⋀[ℂ]^(2*n-k) (Carrier M)) :=
  ((exteriorComplexificationBasisEquiv b k).symm.trans
    ((frameHardLefschetzEquiv b k hk).baseChange ℝ ℂ _ _)).trans
      (exteriorComplexificationBasisEquiv b (2*n-k))

theorem complexFrameHardLefschetzEquiv_tmul (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n)
    (z : ℂ) (x : ⋀[ℝ]^k M) :
    complexFrameHardLefschetzEquiv b k hk
      (exteriorComplexificationBasisEquiv b k (z ⊗ₜ[ℝ] x)) =
    exteriorComplexificationBasisEquiv b (2*n-k)
      (z ⊗ₜ[ℝ] frameHardLefschetzEquiv b k hk x) := by
  simp [complexFrameHardLefschetzEquiv]

end CodexAIGC.MixedHodge.KahlerCovectorOperators