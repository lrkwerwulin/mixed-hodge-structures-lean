import CodexAIGCKahlerComplexTypeRaising
import CodexAIGCKahlerFormComplexification
import CodexAIGCKahlerMetricAdjoint

/-! Actual scalar extension of the original real Lefschetz raising operator.
New prepared source; no compilation claim. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

/-- Original L with the harmless target degree reindexed from k+2 to 2+k. -/
def degreeLefschetzRaisingReindexed (b : PairedFrame n M) (k : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℝ]^(2+k) M) where
  toFun x := ⟨degreeLefschetzRaising b k x,
    by simpa only [Nat.add_comm] using (degreeLefschetzRaising b k x).property⟩
  map_add' x y := by apply Subtype.ext; exact congrArg (fun y : ⋀[ℝ]^(k+2) M => (y : ExteriorAlgebra ℝ M)) ((degreeLefschetzRaising b k).map_add x y)
  map_smul' r x := by apply Subtype.ext; exact congrArg (fun y : ⋀[ℝ]^(k+2) M => (y : ExteriorAlgebra ℝ M)) ((degreeLefschetzRaising b k).map_smul r x)

theorem degreeLefschetzRaisingReindexed_eq_wedge (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℝ]^k M) :
    degreeLefschetzRaisingReindexed b k x =
      FieldExteriorPower.multiplication 2 k (realKahlerDegree b ⊗ₜ[ℝ] x) := by
  apply Subtype.ext
  change (degreeLefschetzRaising b k x : ExteriorAlgebra ℝ M) = _
  rw [degreeLefschetzRaising_coe, frameLefschetzRaising_wedge,
    FieldExteriorPower.multiplication_eq_graded]
  change frameKahlerForm b * (x : ExteriorAlgebra ℝ M) =
    (realKahlerDegree b : ExteriorAlgebra ℝ M) * (x : ExteriorAlgebra ℝ M)
  rw [realKahlerDegree_coe]

theorem degreeLefschetzRaising_complexification (b : PairedFrame n M) (k : ℕ) :
    (exteriorComplexificationBasisEquiv b (2+k)).toLinearMap.comp
      ((degreeLefschetzRaisingReindexed b k).baseChange ℂ) =
    (complexKahlerRaising b k).comp
      (exteriorComplexificationBasisEquiv b k).toLinearMap := by
  apply ((b.exteriorPower k).baseChange ℂ).ext
  intro s
  let x := (b.exteriorPower k) s
  let z : ℂ := 1
  have h := LinearMap.congr_fun
    (exteriorComplexification_multiplication_square b 2 k)
    (((1 : ℂ) ⊗ₜ[ℝ] realKahlerDegree b) ⊗ₜ[ℂ] (z ⊗ₜ[ℝ] x))
  simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    FieldTensor.tensorComplexificationEquiv_symm_tmul, one_mul,
    TensorProduct.map_tmul, LinearEquiv.coe_coe,
    realKahlerDegree_complexification, degreeLefschetzRaisingReindexed_eq_wedge,
    complexKahlerRaising, TensorProduct.mk_apply, Module.Basis.baseChange_apply] using h

end CodexAIGC.MixedHodge.KahlerCovectorOperators