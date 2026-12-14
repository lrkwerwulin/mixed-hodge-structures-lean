import CodexAIGCKahlerCorrectedComplexPrimitiveDecomposition
import CodexAIGCCoefficientFlatness

/-! Source-facing pointwise complex consequences of the actual real operators.
These statements concern covectors; harmonic forms and cohomology require
their separate geometric comparisons. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem degreeLefschetzRaisingPower_injective (b : PairedFrame n M) (k r : ℕ)
    (hk : k ≤ n) (hr : r ≤ n-k) :
    Function.Injective (degreeLefschetzRaisingPower b k r) := by
  intro x y h
  apply frame_raising_power_injective b k r hk hr
  exact (degreeLefschetzRaisingPower_coe b k r x).symm.trans
    ((congrArg (fun z : ⋀[ℝ]^(raisingDegree k r) M => (z : ExteriorAlgebra ℝ M)) h).trans
      (degreeLefschetzRaisingPower_coe b k r y))

theorem complex_degreeLefschetzRaisingPower_injective (b : PairedFrame n M)
    (k r : ℕ) (hk : k ≤ n) (hr : r ≤ n-k) :
    Function.Injective ((degreeLefschetzRaisingPower b k r).baseChange ℂ) :=
  Coefficient.baseChange_injective _ (degreeLefschetzRaisingPower_injective b k r hk hr)

def complexExteriorRaisingPower (b : PairedFrame n M) (k r : ℕ) :
    (⋀[ℂ]^k (Carrier M)) →ₗ[ℂ] (⋀[ℂ]^(raisingDegree k r) (Carrier M)) :=
  (exteriorComplexificationBasisEquiv b (raisingDegree k r)).toLinearMap.comp
    (((degreeLefschetzRaisingPower b k r).baseChange ℂ).comp
      (exteriorComplexificationBasisEquiv b k).symm.toLinearMap)

theorem complexExteriorRaisingPower_injective (b : PairedFrame n M) (k r : ℕ)
    (hk : k ≤ n) (hr : r ≤ n-k) :
    Function.Injective (complexExteriorRaisingPower b k r) :=
  (exteriorComplexificationBasisEquiv b (raisingDegree k r)).injective.comp
    ((complex_degreeLefschetzRaisingPower_injective b k r hk hr).comp
      (exteriorComplexificationBasisEquiv b k).symm.injective)

theorem real_primitive_kernel_eq_raising_kernel (b : PairedFrame n M)
    (k : ℕ) (hk : k ≤ n) :
    LinearMap.ker ((frameLefschetzLowering b).domRestrict (⋀[ℝ]^k M)) =
      LinearMap.ker (degreeLefschetzRaisingPower b k (n-k+1)) := by
  ext x
  change frameLefschetzLowering b x = 0 ↔ degreeLefschetzRaisingPower b k (n-k+1) x = 0
  rw [frame_primitive_iff_raising_power_zero b k x hk]
  constructor
  · intro h
    apply Subtype.ext
    simpa only [degreeLefschetzRaisingPower_coe,ZeroMemClass.coe_zero] using h
  · intro h
    have hc := congrArg (fun z : ⋀[ℝ]^(raisingDegree k (n-k+1)) M =>
      (z : ExteriorAlgebra ℝ M)) h
    simpa only [degreeLefschetzRaisingPower_coe,ZeroMemClass.coe_zero] using hc

theorem complex_primitive_iff_raising_power_zero (b : PairedFrame n M)
    (k : ℕ) (hk : k ≤ n) (x : Carrier (⋀[ℝ]^k M)) :
    ((frameLefschetzLowering b).domRestrict (⋀[ℝ]^k M)).baseChange ℂ x = 0 ↔
      (degreeLefschetzRaisingPower b k (n-k+1)).baseChange ℂ x = 0 := by
  have h := congrArg (fun P : Submodule ℝ (⋀[ℝ]^k M) => P.baseChange ℂ)
    (real_primitive_kernel_eq_raising_kernel b k hk)
  change LinearMap.range ((LinearMap.ker _).subtype.baseChange ℂ) =
    LinearMap.range ((LinearMap.ker _).subtype.baseChange ℂ) at h
  rw [Coefficient.kernel_embedding_range,Coefficient.kernel_embedding_range] at h
  exact show x ∈ LinearMap.ker _ ↔ x ∈ LinearMap.ker _ from h ▸ Iff.rfl

theorem complexExterior_primitive_iff_raising_power_zero (b : PairedFrame n M)
    (k : ℕ) (hk : k ≤ n) (x : ⋀[ℂ]^k (Carrier M)) :
    ((frameLefschetzLowering b).domRestrict (⋀[ℝ]^k M)).baseChange ℂ
      ((exteriorComplexificationBasisEquiv b k).symm x) = 0 ↔
      complexExteriorRaisingPower b k (n-k+1) x = 0 := by
  rw [complex_primitive_iff_raising_power_zero b k hk]
  exact ((exteriorComplexificationBasisEquiv b (raisingDegree k (n-k+1))).map_eq_zero_iff).symm

end CodexAIGC.MixedHodge.KahlerCovectorOperators
