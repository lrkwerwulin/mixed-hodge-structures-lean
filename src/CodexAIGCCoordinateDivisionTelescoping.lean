import CodexAIGCCoordinateDivisionCoefficients

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.CoordinateDivisionTelescoping
open CoordinateDivisionCoefficients
variable {d : ℕ} (i : Fin d)

theorem insert_array (n : ℕ) (j : Fin (n+1)) (z : E d) :
    j.insertNth (z - project i z) (fun k => if j.succAbove k < j then z else project i z) =
      (fun k => if k < j then z else if j = k then z - project i z else project i z) := by
  funext k
  refine Fin.succAboveCases j ?_ ?_ k
  · simp
  · intro l
    rw [Fin.insertNth_apply_succAbove]
    by_cases h : j.succAbove l < j
    · simp [h]
    · simp [h,Fin.ne_succAbove]

theorem term_diagonal (n : ℕ)
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin (n+1) => E d) ℂ)
    (j : Fin (n+1)) (z : E d) :
    A (fun k => if k < j then z else if j = k then z - project i z else project i z) =
      z i * term i n A j (fun _ => z) := by
  rw [← insert_array i n j z,project_sub i z,term_apply]
  change (A.curryMid j (z i • normal i))
      (fun k => if j.succAbove k < j then z else project i z) =
    z i * (A.curryMid j (normal i)) (fun k => if j.succAbove k < j then z else project i z)
  rw [map_smul]
  rfl

theorem diagonal_difference (n : ℕ)
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin (n+1) => E d) ℂ) (z : E d) :
    A (fun _ => z) - A (fun _ => project i z) = z i * coefficient i n A (fun _ => z) := by
  have h := A.toMultilinearMap.map_sub_map_piecewise
    (fun _ => z) (fun _ => project i z) Finset.univ
  have h' : A (fun _ => z) - A (fun _ => project i z) =
      ∑ j : Fin (n+1), A
        (fun k => if k < j then z else if j = k then z - project i z else project i z) := by
    simpa [Finset.piecewise_univ,Finset.mem_univ,true_implies] using h
  rw [h']
  simp only [coefficient,ContinuousMultilinearMap.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => term_diagonal i n A j z)

end CodexAIGC.CoordinateDivisionTelescoping
