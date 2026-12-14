import CodexAIGCPuncturedPolydiskExponential
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology BigOperators ContDiff

namespace CodexAIGC.PuncturedPolydiskCoverFibres

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskAxisFill PuncturedDiscDescent PuncturedPolydiskExponential

variable {d : ℕ} (K : Finset (Fin (d+1)))

private theorem fibre_vector {x y : E (d+1)} (hxy : cover K x = cover K y) :
    ∃ n : Fin (d+1) → ℤ, x = y + ∑ i ∈ K, n i • axis i := by
  have h (i : Fin (d+1)) (hi : i ∈ K) :
      ∃ n : ℤ, x i = y i + n • (2 * (Real.pi : ℂ) * Complex.I) := by
    have he : Complex.exp (x i) = Complex.exp (y i) := by
      simpa only [cover,if_pos hi] using congrFun hxy i
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    refine ⟨n,?_⟩
    rw [← Int.cast_smul_eq_zsmul (R := ℂ),smul_eq_mul]
    exact hn
  let n (i : Fin (d+1)) := if hi : i ∈ K then Classical.choose (h i hi) else 0
  refine ⟨n,?_⟩
  funext j
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  by_cases hj : j ∈ K
  · rw [Finset.sum_eq_single_of_mem j hj (fun i hi hne => by
        simp [axis,Ne.symm hne])]
    simpa [axis,n,hj] using Classical.choose_spec (h j hj)
  · have he : x j = y j := by simpa only [cover,if_neg hj] using congrFun hxy j
    rw [Finset.sum_eq_zero (fun i hi => by
      have hne : j ≠ i := fun hji => hj (hji.symm ▸ hi)
      simp [axis,hne]),add_zero]
    exact he

private theorem periodic_integer {F : Type} {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (a : E (d+1) → F)
    (hP : ∀ i ∈ K, ∀ w ∈ plane K A r, a (w+axis i) = a w)
    {x : E (d+1)} (hx : x ∈ plane K A r) {i : Fin (d+1)} (hi : i ∈ K) (n : ℤ) :
    a (x+n • axis i) = a x := by
  have hm (k : ℤ) : x + k • axis i ∈ plane K A r := by
    rw [← Int.cast_smul_eq_zsmul (R := ℝ)]
    exact translate_mem K hx hi (k : ℝ)
  have hPer : Function.Periodic (fun k : ℤ => a (x+k • axis i)) 1 := by
    intro k
    change a (x+(k+1) • axis i) = a (x+k • axis i)
    rw [add_zsmul,one_zsmul,← add_assoc]
    exact hP i hi _ (hm k)
  have hh := hPer.zsmul n 0
  change a (x + (0 + n • (1 : ℤ)) • axis i) = a (x + (0 : ℤ) • axis i) at hh
  simpa using hh

/-- A function invariant under the individual covering translations is
constant on fibres of the exponential cover inside its domain. -/
theorem eq_on_fibre {F : Type} {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (a : E (d+1) → F)
    (hP : ∀ i ∈ K, ∀ w ∈ plane K A r, a (w+axis i) = a w)
    {x y : E (d+1)} (hy : y ∈ plane K A r) (hxy : cover K x = cover K y) :
    a x = a y := by
  classical
  obtain ⟨n,hn⟩ := fibre_vector K hxy
  rw [hn]
  suffices h : ∀ (J : Finset (Fin (d+1))), J ⊆ K → ∀ z ∈ plane K A r,
      a (z + ∑ i ∈ J, n i • axis i) = a z by
    exact h K Subset.rfl y hy
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    intro hJ z hz
    have hiK : i ∈ K := hJ (Finset.mem_insert_self i J)
    have hJK : J ⊆ K := fun _ hj => hJ (Finset.mem_insert_of_mem hj)
    have hMem : z + n i • axis i ∈ plane K A r := by
      rw [← Int.cast_smul_eq_zsmul (R := ℝ)]
      exact translate_mem K hz hiK (n i : ℝ)
    rw [Finset.sum_insert hi, ← add_assoc, ih hJK _ hMem]
    exact periodic_integer K a hP hz hiK (n i)

def localLift (z w : E (d+1)) : E (d+1) :=
  fun i => if i ∈ K then Complex.log (w i / z i) + Complex.log (z i) else w i

theorem localLift_value {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {z : E (d+1)} (hz : z ∈ domain A r K) : localLift K z z = lift K z := by
  funext i
  by_cases hi : i ∈ K
  · simp [localLift,lift,hi,nonzero A r K hz hi]
  · simp [localLift,lift,hi]

theorem localLift_analytic {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {z : E (d+1)} (hz : z ∈ domain A r K) : AnalyticAt ℂ (localLift K z) z := by
  apply AnalyticAt.pi
  intro i
  by_cases hi : i ∈ K
  · have hu : AnalyticAt ℂ (fun w : E (d+1) => w i / z i) z :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d+1) => ℂ) i).analyticAt z).div_const
    simpa only [localLift,if_pos hi] using
      (hu.clog (by simp [nonzero A r K hz hi])).fun_add
        (analyticAt_const (v := Complex.log (z i)))
  · simp only [localLift,if_neg hi]
    let L : E (d+1) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    change AnalyticAt ℂ L z
    exact L.analyticAt z

/-- The explicit local logarithm is a right inverse near the base point
and takes values inside the covering domain. -/
theorem localLift_near {A : Fin (d+1) → Set ℂ} {r : ℝ} (hA : ∀ i, IsOpen (A i))
    {z : E (d+1)} (hz : z ∈ domain A r K) :
    ∀ᶠ w in 𝓝 z, cover K (localLift K z w) = w ∧ localLift K z w ∈ plane K A r := by
  have hOne (i : Fin (d+1)) : ∀ᶠ w in 𝓝 z, cover K (localLift K z w) i = w i := by
    by_cases hi : i ∈ K
    · have hzi := nonzero A r K hz hi
      have hc : ContinuousAt (fun w : E (d+1) => w i / z i) z :=
        (continuousAt_apply i z).div_const (z i)
      have hNear : ∀ᶠ w in 𝓝 z, w i / z i ∈ Complex.slitPlane :=
        hc.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hzi]))
      filter_upwards [hNear] with w hw
      simp only [cover,localLift,if_pos hi]
      rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hw),
        Complex.exp_log hzi,div_mul_cancel₀ _ hzi]
    · filter_upwards [] with w
      simp [cover,localLift,hi]
  have hAll : ∀ᶠ w in 𝓝 z, ∀ i, cover K (localLift K z w) i = w i :=
    eventually_all.mpr hOne
  have hm : localLift K z z ∈ plane K A r := by
    rw [localLift_value K hz]
    exact lift_mem K hz
  exact hAll.mono (fun w hw => funext hw) |>.and
    ((localLift_analytic K hz).continuousAt.tendsto.eventually ((isOpen_plane K hA r).mem_nhds hm))

#print axioms eq_on_fibre
#print axioms localLift_value
#print axioms localLift_analytic
#print axioms localLift_near

end CodexAIGC.PuncturedPolydiskCoverFibres
