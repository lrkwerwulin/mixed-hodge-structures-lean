import CodexAIGCKahlerPointwiseRepresentation
import CodexAIGCKahlerExteriorEigenspaces
import CodexAIGCSl2GlobalLefschetz

/-! The actual positive Lefschetz power induces an isomorphism of real
covector degrees, derived from the constructed sl2 representation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem frame_exists_hardLefschetzEquiv (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n) :
    ∃ e : (⋀[ℝ]^k M) ≃ₗ[ℝ] (⋀[ℝ]^(2 * n - k) M),
      ∀ x, (e x : ExteriorAlgebra ℝ M) =
        ((frameLefschetzRaising b) ^ (n - k)) (x : ExteriorAlgebra ℝ M) := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) :=
    b.ExteriorAlgebra.finiteDimensional_of_finite
  have hop : LieModule.toEnd ℝ RealSl2 (ExteriorAlgebra ℝ M) Sl2Lefschetz.b =
      frameDegreeCartan b := by
    change frameRepresentation b Sl2Lefschetz.b = frameDegreeCartan b
    exact frameRepresentation_b b
  have hsource : (LieModule.toEnd ℝ RealSl2 (ExteriorAlgebra ℝ M) Sl2Lefschetz.b).eigenspace (-((n - k : ℕ) : ℝ)) =
      (⋀[ℝ]^k M) := by
    have hscalar : -((n - k : ℕ) : ℝ) = (k : ℝ) - n := by
      rw [Nat.cast_sub hk]
      ring
    rw [hop, hscalar, frameDegreeCartan_eigenspace_degree]
  have htarget : (LieModule.toEnd ℝ RealSl2 (ExteriorAlgebra ℝ M) Sl2Lefschetz.b).eigenspace ((n - k : ℕ) : ℝ) =
      (⋀[ℝ]^(2 * n - k) M) := by
    have hk' : k ≤ 2 * n := by omega
    have hscalar : ((n - k : ℕ) : ℝ) = ((2 * n - k : ℕ) : ℝ) - n := by
      rw [Nat.cast_sub hk, Nat.cast_sub hk']
      push_cast
      ring
    rw [hop, hscalar, frameDegreeCartan_eigenspace_degree]
  let e0 := bookLefschetzEquiv (V := ExteriorAlgebra ℝ M) (n - k)
  let es := LinearEquiv.ofEq _ _ hsource.symm
  let et := LinearEquiv.ofEq _ _ htarget
  refine ⟨es.trans (e0.trans et), ?_⟩
  intro x
  change (e0 (es x) : ExteriorAlgebra ℝ M) = _
  have h := bookLefschetzEquiv_coe (V := ExteriorAlgebra ℝ M) (n - k) (es x)
  change (e0 (es x) : ExteriorAlgebra ℝ M) =
    ((frameRepresentation b ell) ^ (n - k)) (es x : ExteriorAlgebra ℝ M) at h
  simpa only [frameRepresentation_ell, es, LinearEquiv.coe_ofEq_apply] using h

def frameHardLefschetzEquiv (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n) :
    (⋀[ℝ]^k M) ≃ₗ[ℝ] (⋀[ℝ]^(2 * n - k) M) :=
  (frame_exists_hardLefschetzEquiv b k hk).choose

@[simp] theorem frameHardLefschetzEquiv_coe (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n)
    (x : ⋀[ℝ]^k M) :
    (frameHardLefschetzEquiv b k hk x : ExteriorAlgebra ℝ M) =
      ((frameLefschetzRaising b) ^ (n - k)) (x : ExteriorAlgebra ℝ M) :=
  (frame_exists_hardLefschetzEquiv b k hk).choose_spec x
end CodexAIGC.MixedHodge.KahlerCovectorOperators