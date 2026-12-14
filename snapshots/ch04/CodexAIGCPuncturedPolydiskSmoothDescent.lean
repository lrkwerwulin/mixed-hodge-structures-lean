import CodexAIGCPuncturedPolydiskCoverDerivative
import CodexAIGCPuncturedPolydiskCoverFibres

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

namespace CodexAIGC.PuncturedPolydiskSmoothDescent

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskAxisFill PuncturedPolydiskExponential PuncturedPolydiskCoverFibres
open PuncturedPolydiskCoverDerivative SmoothCoordinateFormPullback

variable {d p : ℕ} (K : Finset (Fin (d+1)))

private abbrev Form (q : ℕ) := E (d+1) [⋀^Fin q]→L[ℝ] ℂ

def descend (a : E (d+1) → Form (d := d) p) (z : E (d+1)) : Form (d := d) p :=
  (a (lift K z)).compContinuousLinearMap ((logarithmicTangent K z).restrictScalars ℝ)

private theorem branch_derivative {l : E (d+1) → E (d+1)} {z : E (d+1)}
    (hl : DifferentiableAt ℝ l z) (hId : cover K ∘ l =ᶠ[𝓝 z] id) :
    fderiv ℝ l z = (logarithmicTangent K z).restrictScalars ℝ := by
  have he : cover K (l z) = z := hId.self_of_nhds
  have hD : ((differential K (l z)).restrictScalars ℝ).comp (fderiv ℝ l z) =
      ContinuousLinearMap.id ℝ (E (d+1)) := by
    rw [← (((hasFDerivAt_cover K (l z)).restrictScalars ℝ).comp z hl.hasFDerivAt).fderiv,
      hId.fderiv_eq, fderiv_id]
  apply ContinuousLinearMap.ext
  intro v
  have hEv : differential K (l z) (fderiv ℝ l z v) = v :=
    congrArg (fun L : E (d+1) →L[ℝ] E (d+1) => L v) hD
  have hh := logarithmic_right_inverse K (l z) (fderiv ℝ l z v)
  change fderiv ℝ l z v = logarithmicTangent K z v
  simpa only [he,hEv] using hh.symm

/-- The globally defined descended form agrees with pullback by any local
logarithm branch near its base point. -/
private theorem locally_pull {A : Fin (d+1) → Set ℂ} {r : ℝ} (hA : ∀ i, IsOpen (A i))
    (a : E (d+1) → Form (d := d) p)
    (hPer : ∀ i ∈ K, ∀ w ∈ plane K A r, a (w+axis i) = a w)
    {z : E (d+1)} (hz : z ∈ domain A r K) :
    descend K a =ᶠ[𝓝 z] pull (localLift K z) a := by
  let l := localLift K z
  have hNear := localLift_near K hA hz
  have hId : cover K ∘ l =ᶠ[𝓝 z] id := hNear.mono (fun _ hy => hy.1)
  have hNearId : ∀ᶠ y in 𝓝 z, cover K ∘ l =ᶠ[𝓝 y] id := eventually_eventually_nhds.mpr hId
  have hAnalytic := (localLift_analytic K hz).eventually_analyticAt
  have hOpen := (isOpen_domain A r hA K).mem_nhds hz
  filter_upwards [hNear, hNearId, hAnalytic, hOpen] with y hy hIy hLy hUy
  have hFibre : a (lift K y) = a (l y) :=
    eq_on_fibre K a hPer hy.2 ((cover_lift K hUy).trans hy.1.symm)
  have hDerivative := branch_derivative K
    ((hLy.restrictScalars (𝕜 := ℝ)).differentiableAt) hIy
  change (a (lift K y)).compContinuousLinearMap ((logarithmicTangent K y).restrictScalars ℝ) =
    (a (l y)).compContinuousLinearMap (fderiv ℝ l y)
  rw [hFibre, hDerivative]

private theorem pull_smoothAt {a : E (d+1) → Form (d := d) p} {l : E (d+1) → E (d+1)}
    {z : E (d+1)} (hl : ContDiffAt ℝ ∞ l z) (ha : ContDiffAt ℝ ∞ a (l z)) :
    ContDiffAt ℝ ∞ (pull l a) z := by
  let P := Form (d := d) p × (E (d+1) →L[ℝ] E (d+1))
  let op (q : P) := q.1.compContinuousLinearMap q.2
  have hOp : ContDiff ℝ ∞ op :=
    contDiffOn_univ.mp (FiniteDimensionalAlternatingPullback.contDiffOn
      (contDiff_fst.contDiffOn (s := (univ : Set P))) contDiff_snd.contDiffOn)
  have hDeriv : ContDiffAt ℝ ∞ (fderiv ℝ l) z := hl.fderiv_right (by simp)
  exact hOp.contDiffAt.comp z ((ha.comp z hl).prodMk hDeriv)

/-- A smooth periodic form on the logarithmic cover descends to a smooth
form on the original punctured polydisk. -/
theorem smooth {A : Fin (d+1) → Set ℂ} {r : ℝ} (hA : ∀ i, IsOpen (A i))
    (a : E (d+1) → Form (d := d) p) (ha : ContDiffOn ℝ ∞ a (plane K A r))
    (hPer : ∀ i ∈ K, ∀ w ∈ plane K A r, a (w+axis i) = a w) :
    ContDiffOn ℝ ∞ (descend K a) (domain A r K) := by
  intro z hz
  have hMem : localLift K z z ∈ plane K A r := by
    rw [localLift_value K hz]
    exact lift_mem K hz
  have hForm := ha.contDiffAt ((isOpen_plane K hA r).mem_nhds hMem)
  have hL : ContDiffAt ℝ ∞ (localLift K z) z :=
    ((localLift_analytic K hz).restrictScalars (𝕜 := ℝ)).contDiffAt
  exact ((pull_smoothAt hL hForm).congr_of_eventuallyEq (locally_pull K hA a hPer hz)).contDiffWithinAt

/-- The descended form pulls back to the original periodic form on the cover. -/
theorem pull_descend {A : Fin (d+1) → Set ℂ} {r : ℝ} (hr : 0 < r)
    (a : E (d+1) → Form (d := d) p)
    (hPer : ∀ i ∈ K, ∀ x ∈ plane K A r, a (x+axis i) = a x) :
    EqOn (pull (cover K) (descend K a)) a (plane K A r) := by
  intro w hw
  have hC := cover_mem K hr hw
  have ha := eq_on_fibre K a hPer hw (cover_lift K hC)
  ext v
  change a (lift K (cover K w))
      (fun i => logarithmicTangent K (cover K w) (fderiv ℝ (cover K) w (v i))) = a w v
  rw [ha,real_derivative]
  exact congrArg (a w) (funext (fun i => logarithmic_right_inverse K w (v i)))

/-- Exterior differentiation commutes with descending a smooth periodic form. -/
theorem exterior {A : Fin (d+1) → Set ℂ} {r : ℝ} (hA : ∀ i, IsOpen (A i))
    (a : E (d+1) → Form (d := d) p) (ha : ContDiffOn ℝ ∞ a (plane K A r))
    (hPer : ∀ i ∈ K, ∀ w ∈ plane K A r, a (w+axis i) = a w) :
    EqOn (extDeriv (descend K a)) (descend K (extDeriv a)) (domain A r K) := by
  intro z hz
  let l := localLift K z
  have hNear := localLift_near K hA hz
  have hId : cover K ∘ l =ᶠ[𝓝 z] id := hNear.mono (fun _ hy => hy.1)
  have hMem : l z ∈ plane K A r := by
    change localLift K z z ∈ plane K A r
    rw [localLift_value K hz]
    exact lift_mem K hz
  have hL := (localLift_analytic K hz).restrictScalars (𝕜 := ℝ)
  have hAD := (ha.contDiffAt ((isOpen_plane K hA r).mem_nhds hMem)).differentiableAt (by simp)
  rw [(locally_pull K hA a hPer hz).extDeriv_eq, exterior_apply (hL.contDiffAt (n := 2)) hAD]
  change (extDeriv a (l z)).compContinuousLinearMap (fderiv ℝ l z) =
    (extDeriv a (lift K z)).compContinuousLinearMap ((logarithmicTangent K z).restrictScalars ℝ)
  rw [branch_derivative K hL.differentiableAt hId]
  exact congrArg (fun w => (extDeriv a w).compContinuousLinearMap
    ((logarithmicTangent K z).restrictScalars ℝ)) (localLift_value K hz)

#print axioms smooth
#print axioms pull_descend
#print axioms exterior

end CodexAIGC.PuncturedPolydiskSmoothDescent
