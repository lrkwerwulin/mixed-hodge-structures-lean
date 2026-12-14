import CodexAIGCTateComplexLattice
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! Literal period-normalized bilinear pairings into the actual Tate
coefficient lattice, and recovery of the original coefficient pairing.
Hodge compatibility and Weil positivity are separate results. -/
noncomputable section
namespace CodexAIGC.MixedHodge.TateComplexLattice
variable {R V : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup V] [Module R V]
  (hR : Function.Injective (algebraMap R ℂ)) (k : ℤ)

def normalizedPairing (Q : LinearMap.BilinForm R V) :
    V →ₗ[R] V →ₗ[R] Carrier R (-k) :=
  Q.compr₂ (coefficientEquiv R (-k) hR).toLinearMap

def coefficientPairing (S : V →ₗ[R] V →ₗ[R] Carrier R (-k)) :
    LinearMap.BilinForm R V :=
  S.compr₂ (coefficientEquiv R (-k) hR).symm.toLinearMap

@[simp] theorem normalizedPairing_apply (Q : LinearMap.BilinForm R V) (x y : V) :
    normalizedPairing hR k Q x y = coefficientEquiv R (-k) hR (Q x y) := rfl

@[simp] theorem coefficientPairing_apply (S : V →ₗ[R] V →ₗ[R] Carrier R (-k)) (x y : V) :
    coefficientPairing hR k S x y = (coefficientEquiv R (-k) hR).symm (S x y) := rfl

@[simp] theorem coefficientPairing_normalized (Q : LinearMap.BilinForm R V) :
    coefficientPairing hR k (normalizedPairing hR k Q) = Q := by
  ext x y
  exact (coefficientEquiv R (-k) hR).symm_apply_apply (Q x y)

@[simp] theorem normalizedPairing_coefficient (S : V →ₗ[R] V →ₗ[R] Carrier R (-k)) :
    normalizedPairing hR k (coefficientPairing hR k S) = S := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact (coefficientEquiv R (-k) hR).apply_symm_apply (S x y)

theorem normalizedPairing_period (Q : LinearMap.BilinForm R V) (x y : V) :
    (normalizedPairing hR k Q x y : ℂ) = period (-k) * algebraMap R ℂ (Q x y) := by
  rw [normalizedPairing_apply, coefficientEquiv_coe, mul_comm]

theorem normalizedPairing_recovery (Q : LinearMap.BilinForm R V) (x y : V) :
    period k * (normalizedPairing hR k Q x y : ℂ) = algebraMap R ℂ (Q x y) := by
  rw [normalizedPairing_period, ← mul_assoc, period_mul_neg, one_mul]

theorem coefficientPairing_recovery (S : V →ₗ[R] V →ₗ[R] Carrier R (-k)) (x y : V) :
    period k * (S x y : ℂ) = algebraMap R ℂ (coefficientPairing hR k S x y) := by
  have h := normalizedPairing_recovery hR k (coefficientPairing hR k S) x y
  rwa [normalizedPairing_coefficient] at h

theorem normalizedPairing_symmetry_iff (Q : LinearMap.BilinForm R V) (ε : R) :
    (∀ x y, normalizedPairing hR k Q x y = ε • normalizedPairing hR k Q y x) ↔
      ∀ x y, Q x y = ε * Q y x := by
  constructor
  · intro h x y
    apply (coefficientEquiv R (-k) hR).injective
    simpa only [normalizedPairing_apply, ← map_smul, smul_eq_mul] using h x y
  · intro h x y
    rw [normalizedPairing_apply, normalizedPairing_apply, h x y]
    exact (coefficientEquiv R (-k) hR).map_smul ε (Q y x)

end CodexAIGC.MixedHodge.TateComplexLattice
