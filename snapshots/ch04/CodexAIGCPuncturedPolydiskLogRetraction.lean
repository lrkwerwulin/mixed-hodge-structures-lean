import CodexAIGCPuncturedPolydiskExponential
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped ContDiff

namespace CodexAIGC.PuncturedPolydiskLogRetraction

open CoordinateDivisionCoefficients (E)
open PuncturedDiscDescent PuncturedPolydiskExponential

variable {d : ℕ} (K : Finset (Fin (d+1)))

def projection : E (d+1) →L[ℝ] E (d+1) :=
  ContinuousLinearMap.pi fun i => if i ∈ K then
    (Complex.imCLM.comp (ContinuousLinearMap.proj i)).smulRight Complex.I else 0

def center (r : ℝ) : E (d+1) :=
  fun i => if i ∈ K then ((Real.log r - 1 : ℝ) : ℂ) else 0

def retract (r : ℝ) (w : E (d+1)) : E (d+1) :=
  projection K w + center K r

def path (r : ℝ) (z : ℝ × E (d+1)) : E (d+1) :=
  (1-z.1) • z.2 + z.1 • retract K r z.2

theorem projection_apply (w : E (d+1)) (i : Fin (d+1)) :
    projection K w i = if i ∈ K then (w i).im • Complex.I else 0 := by
  by_cases hi : i ∈ K <;> simp [projection,hi]

theorem retract_mem {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (hA : ∀ i ∉ K, A i = ball (0 : ℂ) r) (hr : 0 < r) (w : E (d+1)) :
    retract K r w ∈ plane K A r := by
  intro i _
  change (projection K w i + center K r i) ∈ (if i ∈ K then halfPlane r else A i)
  by_cases hi : i ∈ K
  · simp only [projection_apply,center,if_pos hi,halfPlane,mem_setOf_eq,Complex.add_re,
      Complex.smul_re,Complex.I_re,smul_zero,zero_add,Complex.ofReal_re]
    linarith
  · simp [projection_apply,center,hi,hA i hi,hr]

theorem convex_plane {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (hA : ∀ i ∉ K, A i = ball (0 : ℂ) r) :
    Convex ℝ (plane K A r) := by
  apply convex_pi
  intro i _
  by_cases hi : i ∈ K
  · rw [if_pos hi]
    exact convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (Real.log r)
  · rw [if_neg hi,hA i hi]
    exact convex_ball _ _

theorem path_mapsTo {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (hA : ∀ i ∉ K, A i = ball (0 : ℂ) r) (hr : 0 < r) :
    MapsTo (path K r) (Icc (0 : ℝ) 1 ×ˢ plane K A r) (plane K A r) := by
  intro z hz
  exact (convex_iff_add_mem.mp (convex_plane K hA)) hz.2 (retract_mem K hA hr z.2)
    (sub_nonneg.mpr hz.1.2) hz.1.1 (sub_add_cancel 1 z.1)

theorem path_smooth (r : ℝ) : ContDiff ℝ ∞ (path K r) := by
  have hR : ContDiff ℝ ∞ (retract K r) := (projection K).contDiff.add contDiff_const
  exact ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul (hR.comp contDiff_snd))

theorem path_zero (r : ℝ) (w : E (d+1)) : path K r (0,w) = w := by
  simp [path]

theorem path_one (r : ℝ) (w : E (d+1)) : path K r (1,w) = retract K r w := by
  simp [path]

theorem projection_axis {i : Fin (d+1)} (hi : i ∈ K) :
    projection K (axis i) = axis i := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [projection_apply, if_pos hi]
    apply Complex.ext <;> simp [axis,Complex.mul_re,Complex.mul_im]
  · simp [projection_apply,axis,hj]

/-- The deformation commutes with each covering translation. -/
theorem path_translate (r : ℝ) (z : ℝ × E (d+1)) {i : Fin (d+1)} (hi : i ∈ K) :
    path K r (z + (0,axis i)) = path K r z + axis i := by
  have h : retract K r (z.2 + axis i) = retract K r z.2 + axis i := by
    simp only [retract,map_add,projection_axis K hi]
    abel
  simp only [path,Prod.fst_add,Prod.snd_add,add_zero]
  rw [h,smul_add,smul_add]
  rw [show (1-z.1) • z.2 + (1-z.1) • axis i +
      (z.1 • retract K r z.2 + z.1 • axis i) =
      ((1-z.1) • z.2 + z.1 • retract K r z.2) +
        ((1-z.1) • axis i + z.1 • axis i) by abel,
    ← add_smul, sub_add_cancel, one_smul]

#print axioms path_mapsTo
#print axioms path_smooth
#print axioms path_translate

end CodexAIGC.PuncturedPolydiskLogRetraction
