import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
open Function
namespace CodexAIGC.RealAlternatingKernelCriterion
variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem two_collinear (a : E [⋀^ι]→ₗ[ℝ] ℂ) (v : ι → E) {i j : ι}
    (hij : i ≠ j) (r s : ℝ) (w : E) :
    a (update (update v i (r • w)) j (s • w)) = 0 := by
  rw [a.map_update_smul,Function.update_comm hij,a.map_update_smul]
  rw [a.map_update_update v hij.symm w,smul_zero,smul_zero]

theorem eq_zero (a : E [⋀^ι]→ₗ[ℝ] ℂ) (l : E →ₗ[ℝ] ℝ) (w : E) (hw : l w = 1)
    (hker : ∀ v : ι → E, (∀ i, l (v i) = 0) → a v = 0)
    (hone : ∀ (v : ι → E) (i : ι), (∀ j, j ≠ i → l (v j) = 0) → a (update v i w) = 0) :
    a = 0 := by
  classical
  ext v
  let u : ι → E := fun i => l (v i) • w
  let k : ι → E := fun i => v i - u i
  have hk (i : ι) : l (k i) = 0 := by
    simp only [k,u,map_sub,map_smul,hw,smul_eq_mul,mul_one,sub_self]
  have hv : v = u + k := by
    funext i
    change v i = u i + (v i - u i)
    abel
  rw [hv,a.map_add_univ]
  apply Finset.sum_eq_zero
  intro s hs
  by_cases h0 : s = ∅
  · subst s
    simpa only [Finset.piecewise_empty] using hker k hk
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  by_cases hsingle : s = {i}
  · subst s
    have he : Finset.piecewise ({i} : Finset ι) u k = update k i (l (v i) • w) := by
      funext j
      by_cases hji : j = i <;> simp [Finset.piecewise,hji,u]
    rw [he,a.map_update_smul,hone k i (fun j hj => hk j),smul_zero]
  · have hj : ∃ j ∈ s, j ≠ i := by
      by_contra! h
      apply hsingle
      ext j
      constructor
      · intro hjs
        exact Finset.mem_singleton.mpr (h j hjs)
      · intro hji
        rw [Finset.mem_singleton] at hji
        simpa only [hji] using hi
    obtain ⟨j,hjs,hji⟩ := hj
    let t := s.piecewise u k
    have hti : t i = l (v i) • w := by simp only [t,Finset.piecewise,if_pos hi,u]
    have htj : t j = l (v j) • w := by simp only [t,Finset.piecewise,if_pos hjs,u]
    have he : t = update (update t i (l (v i) • w)) j (l (v j) • w) := by
      rw [← hti,Function.update_eq_self,← htj,Function.update_eq_self]
    change a t = 0
    rw [he]
    exact two_collinear a t hji.symm _ _ w

end CodexAIGC.RealAlternatingKernelCriterion
