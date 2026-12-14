import CodexAIGCPuncturedPolydiskAxisFill
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology

namespace CodexAIGC.PuncturedPolydiskExponential

open CoordinateDivisionCoefficients (E)
open PuncturedDiscDescent PuncturedPolydiskAxisFill

variable {d : ℕ} (K : Finset (Fin (d+1)))

def plane (A : Fin (d+1) → Set ℂ) (r : ℝ) : Set (E (d+1)) :=
  univ.pi (fun i => if i ∈ K then halfPlane r else A i)

def cover (w : E (d+1)) : E (d+1) :=
  fun i => if i ∈ K then Complex.exp (w i) else w i

def lift (z : E (d+1)) : E (d+1) :=
  fun i => if i ∈ K then Complex.log (z i) else z i

def axis (i : Fin (d+1)) : E (d+1) :=
  fun j => if j = i then 2 * (Real.pi : ℂ) * Complex.I else 0

theorem isOpen_plane {A : Fin (d+1) → Set ℂ} (hA : ∀ i, IsOpen (A i)) (r : ℝ) :
    IsOpen (plane K A r) := by
  apply isOpen_set_pi finite_univ
  intro i _
  by_cases hi : i ∈ K
  · rw [if_pos hi]
    exact isOpen_lt Complex.continuous_re continuous_const
  · rw [if_neg hi]
    exact hA i

theorem cover_mem {A : Fin (d+1) → Set ℂ} {r : ℝ} (hr : 0 < r)
    {w : E (d+1)} (hw : w ∈ plane K A r) : cover K w ∈ domain A r K := by
  intro i _
  have hi := hw i (mem_univ i)
  change w i ∈ (if i ∈ K then halfPlane r else A i) at hi
  change (if i ∈ K then Complex.exp (w i) else w i) ∈
    (if i ∈ K then puncturedDisc r else A i)
  split_ifs at * with h
  · exact exp_mem hr hi
  · exact hi

theorem lift_mem {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {z : E (d+1)} (hz : z ∈ domain A r K) : lift K z ∈ plane K A r := by
  intro i _
  have hi := hz i (mem_univ i)
  change z i ∈ (if i ∈ K then puncturedDisc r else A i) at hi
  change (if i ∈ K then Complex.log (z i) else z i) ∈
    (if i ∈ K then halfPlane r else A i)
  split_ifs at * with h
  · exact log_mem hi
  · exact hi

theorem cover_lift {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {z : E (d+1)} (hz : z ∈ domain A r K) : cover K (lift K z) = z := by
  funext i
  by_cases hi : i ∈ K
  · simp only [cover,lift,if_pos hi]
    exact Complex.exp_log (nonzero A r K hz hi)
  · simp only [cover,lift,if_neg hi]

theorem cover_smooth : ContDiff ℝ ∞ (cover K) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∈ K
  · simpa only [cover,if_pos hi] using (contDiff_apply ℝ ℂ i).cexp (n := ∞)
  · simpa only [cover,if_neg hi] using (contDiff_apply ℝ ℂ (n := ∞) i)

theorem translate_mem {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {w : E (d+1)} (hw : w ∈ plane K A r) {i : Fin (d+1)} (hi : i ∈ K) (t : ℝ) :
    w + t • axis i ∈ plane K A r := by
  intro j hj
  by_cases hj' : j = i
  · subst j
    have h : w i ∈ halfPlane r := by simpa only [if_pos hi] using hw i hj
    change (w i).re < Real.log r at h
    change (w i + t • axis i i) ∈ (if i ∈ K then halfPlane r else A i)
    simpa [halfPlane,axis,hi,Complex.mul_re] using h
  · simpa only [Pi.add_apply,Pi.smul_apply,axis,if_neg hj',smul_zero,add_zero] using hw j hj

theorem cover_translate (w : E (d+1)) (i : Fin (d+1)) (n : ℤ) :
    cover K (w + n • axis i) = if i ∈ K then cover K w else cover K w + n • axis i := by
  funext j
  by_cases hi : i ∈ K <;> by_cases hj : j = i
  · subst j
    simp only [cover,if_pos hi,Pi.add_apply,Pi.smul_apply,axis]
    exact Complex.exp_periodic.zsmul n _
  · simp [cover,axis,hi,hj]
  · subst j
    simp [cover,axis,hi]
  · simp [cover,axis,hi,hj]

#print axioms cover_mem
#print axioms cover_lift
#print axioms cover_smooth
#print axioms translate_mem
#print axioms cover_translate

end CodexAIGC.PuncturedPolydiskExponential
