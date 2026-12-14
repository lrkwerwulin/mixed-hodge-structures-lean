import CodexAIGCPuncturedPolydiskCoverNormalForm
import CodexAIGCPuncturedPolydiskConstantLogForms
import CodexAIGCPuncturedPolydiskSmoothDescent

noncomputable section
set_option autoImplicit false

open Metric Set
open scoped ContDiff

namespace CodexAIGC.PuncturedPolydiskSmoothSurjectivity

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskExponential PuncturedPolydiskCoverDerivative PuncturedPolydiskAxisFill
open SmoothCoordinateFormPullback PuncturedPolydiskSmoothDescent

variable {d p : ℕ} (K : Finset (Fin (d+1)))

private abbrev RForm (q : ℕ) := E (d+1) [⋀^Fin q]→L[ℝ] ℂ
private abbrev CForm (q : ℕ) := E (d+1) [⋀^Fin q]→L[ℂ] ℂ

private theorem descend_pull {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (a : E (d+1) → RForm (d := d) p) {z : E (d+1)} (hz : z ∈ domain A r K) :
    descend K (pull (cover K) a) z = a z := by
  let w := lift K z
  have hw : cover K w = z := cover_lift K hz
  have hLeft (v : E (d+1)) :
      differential K w (logarithmicTangent K z v) = v := by
    rw [← hw]
    funext i
    by_cases hi : i ∈ K
    · simp only [logarithmicTangent,differential,diagonal_apply,cover,if_pos hi]
      rw [mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
    · simp only [logarithmicTangent,differential,diagonal_apply,if_neg hi,mul_one]
  ext v
  change a (cover K w) (fun i => fderiv ℝ (cover K) w (logarithmicTangent K z (v i))) = a z v
  rw [hw,real_derivative]
  exact congrArg (a z) (funext (fun i => hLeft (v i)))

set_option maxHeartbeats 1700000 in
/-- In positive degree, every smooth closed form on the original punctured
polydisk is cohomologous to a closed holomorphic logarithmic form. -/
theorem exists_holomorphic {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (hA : ∀ i, IsOpen (A i)) (hDisk : ∀ i ∉ K, A i = ball (0 : ℂ) r) (hr : 0 < r)
    (a : E (d+1) → RForm (d := d) (p+1))
    (ha : ContDiffOn ℝ ∞ a (domain A r K)) (hD : EqOn (extDeriv a) 0 (domain A r K)) :
    ∃ (b : E (d+1) → CForm (d := d) (p+1)) (c : E (d+1) → RForm (d := d) p),
      AnalyticOnNhd ℂ b (domain A r K) ∧ EqOn (extDeriv b) 0 (domain A r K) ∧
      ContDiffOn ℝ ∞ c (domain A r K) ∧
      EqOn (extDeriv c) (fun z => a z - (b z).restrictScalars ℝ) (domain A r K) := by
  let u := pull (cover K) a
  have hMap : MapsTo (cover K) (plane K A r) (domain A r K) :=
    fun _ hw => cover_mem K hr hw
  have hS := cover_smooth K
  have hu : ContDiffOn ℝ ∞ u (plane K A r) := SmoothCoordinateFormPullback.smooth hS hMap ha
  have h2 : ContDiff ℝ 2 (cover K) := hS.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  have huD : EqOn (extDeriv u) 0 (plane K A r) :=
    SmoothCoordinateFormPullback.closed (isOpen_domain A r hA K) h2 hMap ha hD
  have huP (i : Fin (d+1)) (hi : i ∈ K) : Function.Periodic u (axis i) :=
    SmoothCoordinateFormPullback.periodic a (axis i)
      (fun w => by simpa only [one_zsmul,if_pos hi] using cover_translate K w i 1)
  obtain ⟨B,η,hη,hηP,hηD⟩ :=
    PuncturedPolydiskCoverNormalForm.normal K hA hDisk hr u hu huD (fun i hi w _ => huP i hi w)
  let b := PuncturedPolydiskConstantLogForms.form K B
  refine ⟨b,descend K η,PuncturedPolydiskConstantLogForms.analytic K B,
    PuncturedPolydiskConstantLogForms.closed K B,
    PuncturedPolydiskSmoothDescent.smooth K hA η hη hηP,?_⟩
  intro z hz
  have he := PuncturedPolydiskSmoothDescent.exterior K hA η hη hηP hz
  change extDeriv (descend K η) z = descend K (extDeriv η) z at he
  change extDeriv (descend K η) z = a z - (b z).restrictScalars ℝ
  rw [he]
  let L : RForm (d := d) (p+1) →L[ℝ] RForm (d := d) (p+1) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM ((logarithmicTangent K z).restrictScalars ℝ)
  change L (extDeriv η (lift K z)) = _
  have hw : extDeriv η (lift K z) = u (lift K z) - B.restrictScalars ℝ :=
    hηD (lift_mem K hz)
  rw [hw,map_sub]
  have h1 : L (u (lift K z)) = a z := descend_pull K a hz
  have h2 : L (B.restrictScalars ℝ) = (b z).restrictScalars ℝ := by
    ext v
    rfl
  rw [h1,h2]

#print axioms exists_holomorphic

end CodexAIGC.PuncturedPolydiskSmoothSurjectivity
