import CodexAIGCKahlerRaisingPowersHodgeTypes
import CodexAIGCKahlerComplexHardLefschetzEquiv

/-! Actual real hard Lefschetz preserves the corrected complex types after
scalar extension. Prepared source, without a preservation hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def exteriorDegreeCast (j k : ℕ) (h : j=k) : (⋀[ℝ]^j M) ≃ₗ[ℝ] (⋀[ℝ]^k M) :=
  LinearEquiv.ofEq _ _ (by rw [h])

@[simp] theorem exteriorDegreeCast_coe (j k : ℕ) (h : j=k) (x : ⋀[ℝ]^j M) :
    (exteriorDegreeCast j k h x : ExteriorAlgebra ℝ M) = x := by
  subst k
  rfl

theorem frameHardLefschetzEquiv_eq_raisingPower (b : PairedFrame n M)
    (k : ℕ) (hk : k ≤ n) :
    (frameHardLefschetzEquiv b k hk).toLinearMap =
    (exteriorDegreeCast (raisingDegree k (n-k)) (2*n-k)
      (by rw [raisingDegree_eq]; omega)).toLinearMap.comp
        (degreeLefschetzRaisingPower b k (n-k)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (frameHardLefschetzEquiv b k hk x : ExteriorAlgebra ℝ M) =
    (exteriorDegreeCast (raisingDegree k (n-k)) (2*n-k) (by rw [raisingDegree_eq]; omega) (degreeLefschetzRaisingPower b k (n-k) x) : ExteriorAlgebra ℝ M)
  rw [frameHardLefschetzEquiv_coe]
  change ((frameLefschetzRaising b)^(n-k)) (x : ExteriorAlgebra ℝ M) =
    (exteriorDegreeCast (raisingDegree k (n-k)) (2*n-k) (by rw [raisingDegree_eq]; omega) (degreeLefschetzRaisingPower b k (n-k) x) : ExteriorAlgebra ℝ M)
  rw [exteriorDegreeCast_coe,degreeLefschetzRaisingPower_coe]

variable [FiniteDimensional ℝ M]

theorem exteriorDegreeCast_mem_component (b : PairedFrame n M) (j k : ℕ) (h : j=k)
    (p : ℤ) {x : Carrier (⋀[ℝ]^j M)}
    (hx : x ∈ ((framePureHodgeStructure b).toFieldPure.exteriorPower j).component p
      ((j:ℤ)-p)) :
    (exteriorDegreeCast j k h).toLinearMap.baseChange ℂ x ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p) := by
  subst k
  simpa [exteriorDegreeCast] using hx

theorem frameHardLefschetz_mem_component (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n)
    (p : ℤ) {x : Carrier (⋀[ℝ]^k M)}
    (hx : x ∈ ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p)) :
    (frameHardLefschetzEquiv b k hk).toLinearMap.baseChange ℂ x ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower (2*n-k)).component
        (p+(n-k:ℕ)) (((2*n-k:ℕ):ℤ)-(p+(n-k:ℕ))) := by
  have h := degreeLefschetzRaisingPower_mem_component b k (n-k) p hx
  have hcast := exteriorDegreeCast_mem_component b (raisingDegree k (n-k)) (2*n-k)
    (by rw [raisingDegree_eq]; omega) (p+(n-k:ℕ)) h
  rw [frameHardLefschetzEquiv_eq_raisingPower,LinearMap.baseChange_comp]
  exact hcast

end CodexAIGC.MixedHodge.KahlerCovectorOperators