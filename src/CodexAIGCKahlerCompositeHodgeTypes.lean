import CodexAIGCKahlerPrimitiveSpectralBasis
import CodexAIGCKahlerHardLefschetzHodgeTypes
import CodexAIGCKahlerLoweringComplexification

/-! Actual L Lambda preserves genuine Hodge components. Both degree shifts
are inherited from the verified scalar-extension squares for the original
real raising and lowering operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem degreeLefschetzRaising_eq_cast (b : PairedFrame n M) (k : ℕ) :
    degreeLefschetzRaising b k =
      (exteriorDegreeCast (2+k) (k+2) (by omega)).toLinearMap.comp
        (degreeLefschetzRaisingReindexed b k) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (degreeLefschetzRaising b k x : ExteriorAlgebra ℝ M) =
    (exteriorDegreeCast (2+k) (k+2) (by omega) (degreeLefschetzRaisingReindexed b k x) : ExteriorAlgebra ℝ M)
  rw [exteriorDegreeCast_coe]
  rfl

theorem degreeLefschetzComposite_eq (b : PairedFrame n M) (k : ℕ) :
    degreeLefschetzComposite b (k+2) =
      (degreeLefschetzRaising b k).comp (degreeLefschetzLowering b k) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [degreeLefschetzComposite_coe,LinearMap.comp_apply,
    degreeLefschetzRaising_coe,degreeLefschetzLowering_coe]

variable [FiniteDimensional ℝ M]

theorem real_degreeLefschetzRaising_mem_component (b : PairedFrame n M) (k : ℕ) (p : ℤ)
    {x : Carrier (⋀[ℝ]^k M)}
    (hx : x ∈ ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p)) :
    (degreeLefschetzRaising b k).baseChange ℂ x ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower (k+2)).component (p+1)
        (((k+2:ℕ):ℤ)-(p+1)) := by
  have h := real_degreeLefschetzRaisingReindexed_mem_component b k p hx
  have hcast := exteriorDegreeCast_mem_component b (2+k) (k+2) (by omega) (p+1) h
  rw [degreeLefschetzRaising_eq_cast,LinearMap.baseChange_comp]
  exact hcast

theorem degreeLefschetzComposite_mem_component (b : PairedFrame n M) (k : ℕ) (p : ℤ)
    {x : Carrier (⋀[ℝ]^(k+2) M)}
    (hx : x ∈ ((framePureHodgeStructure b).toFieldPure.exteriorPower (k+2)).component p
      (((k+2:ℕ):ℤ)-p)) :
    (degreeLefschetzComposite b (k+2)).baseChange ℂ x ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower (k+2)).component p
        (((k+2:ℕ):ℤ)-p) := by
  have hlow := real_degreeLefschetzLowering_mem_component b k p hx
  have hhigh := real_degreeLefschetzRaising_mem_component b k (p-1) hlow
  rw [degreeLefschetzComposite_eq,LinearMap.baseChange_comp]
  have hp : p-1+1=p := by omega
  simpa only [LinearMap.comp_apply,hp] using hhigh

end CodexAIGC.MixedHodge.KahlerCovectorOperators