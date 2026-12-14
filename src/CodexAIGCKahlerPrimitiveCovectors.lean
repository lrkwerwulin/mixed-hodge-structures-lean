import CodexAIGCKahlerPointwiseRepresentation
import CodexAIGCSl2PrimitiveCriterion
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! Genuine real pointwise primitive statements from the constructed
exterior representation. These do not assume a Lefschetz isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem frame_primitive_degree_le (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℝ]^k M) (hne : (x : ExteriorAlgebra ℝ M) ≠ 0)
    (hp : frameLefschetzLowering b x = 0) : k ≤ n := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) :=
    b.ExteriorAlgebra.finiteDimensional_of_finite
  have hx : ⁅Sl2Lefschetz.b, (x : ExteriorAlgebra ℝ M)⁆ =
      ((k : ℝ) - n) • (x : ExteriorAlgebra ℝ M) := by
    change frameRepresentation b Sl2Lefschetz.b x = _
    rw [frameRepresentation_b]
    exact frameDegreeCartan_degree b k x
  have hprim : ⁅lambda, (x : ExteriorAlgebra ℝ M)⁆ = 0 := by
    change frameRepresentation b lambda x = 0
    simpa only [frameRepresentation_lambda] using hp
  have h := (bookPrimitiveVector hne hprim hx).weight_nonpos bookBasis_triple
  exact_mod_cast (sub_nonpos.mp h)

theorem frame_primitive_high_degree_zero (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℝ]^k M) (hk : n < k) (hp : frameLefschetzLowering b x = 0) : x = 0 := by
  apply Subtype.ext
  by_contra hne
  exact (Nat.not_le_of_lt hk) (frame_primitive_degree_le b k x hne hp)

theorem frame_primitive_iff_raising_power_zero (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℝ]^k M) (hk : k ≤ n) :
    frameLefschetzLowering b x = 0 ↔
      ((frameLefschetzRaising b) ^ (n - k + 1)) (x : ExteriorAlgebra ℝ M) = 0 := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) :=
    b.ExteriorAlgebra.finiteDimensional_of_finite
  have hx : ⁅Sl2Lefschetz.b, (x : ExteriorAlgebra ℝ M)⁆ =
      -((n - k : ℕ) : ℝ) • (x : ExteriorAlgebra ℝ M) := by
    change frameRepresentation b Sl2Lefschetz.b x = _
    rw [frameRepresentation_b, frameDegreeCartan_degree, Nat.cast_sub hk]
    congr 1
    ring
  have h := book_primitive_iff_raising_power_zero (n - k) (x : ExteriorAlgebra ℝ M) hx
  change frameRepresentation b lambda x = 0 ↔
    ((frameRepresentation b ell) ^ (n - k + 1)) (x : ExteriorAlgebra ℝ M) = 0 at h
  simpa only [frameRepresentation_lambda, frameRepresentation_ell] using h

theorem frame_primitive_raising_above_zero (b : PairedFrame n M) (k r : ℕ)
    (x : ⋀[ℝ]^k M) (hk : k ≤ n) (hp : frameLefschetzLowering b x = 0)
    (hr : n - k < r) :
    ((frameLefschetzRaising b) ^ r) (x : ExteriorAlgebra ℝ M) = 0 := by
  have hzero := (frame_primitive_iff_raising_power_zero b k x hk).mp hp
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
  rw [hj, show n - k + 1 + j = j + (n - k + 1) by omega,
    pow_add, Module.End.mul_apply, hzero, map_zero]
theorem frame_raising_power_injective (b : PairedFrame n M) (k r : ℕ)
    (hk : k ≤ n) (hr : r ≤ n - k) :
    Function.Injective (fun x : ⋀[ℝ]^k M =>
      ((frameLefschetzRaising b) ^ r) (x : ExteriorAlgebra ℝ M)) := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) :=
    b.ExteriorAlgebra.finiteDimensional_of_finite
  intro x y hxy
  change ((frameLefschetzRaising b) ^ r) (x : ExteriorAlgebra ℝ M) =
    ((frameLefschetzRaising b) ^ r) (y : ExteriorAlgebra ℝ M) at hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hw : ⁅Sl2Lefschetz.b, ((x - y : ⋀[ℝ]^k M) : ExteriorAlgebra ℝ M)⁆ =
      -((n - k : ℕ) : ℝ) • ((x - y : ⋀[ℝ]^k M) : ExteriorAlgebra ℝ M) := by
    change frameRepresentation b Sl2Lefschetz.b (x - y : ⋀[ℝ]^k M) = _
    rw [frameRepresentation_b, frameDegreeCartan_degree, Nat.cast_sub hk]
    congr 1
    ring
  apply book_lefschetz_kernel_zero (n - k)
    (((x - y : ⋀[ℝ]^k M) : ExteriorAlgebra ℝ M)) hw
  change ((frameRepresentation b ell) ^ (n - k))
    (((x - y : ⋀[ℝ]^k M) : ExteriorAlgebra ℝ M)) = 0
  rw [frameRepresentation_ell]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  rw [hj, show r + j = j + r by omega, pow_add, Module.End.mul_apply]
  have hz : ((frameLefschetzRaising b) ^ r)
      (((x - y : ⋀[ℝ]^k M) : ExteriorAlgebra ℝ M)) = 0 := by
    change ((frameLefschetzRaising b) ^ r) ((x : ExteriorAlgebra ℝ M) - y) = 0
    rw [map_sub, hxy, sub_self]
  rw [hz, map_zero]
end CodexAIGC.MixedHodge.KahlerCovectorOperators