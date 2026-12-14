import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.CoordinateDivisionCoefficients
abbrev E (d : ℕ) := Fin d → ℂ
variable {d : ℕ} (i : Fin d)

def normal : E d := Pi.single i 1

def project : E d →L[ℂ] E d :=
  ContinuousLinearMap.pi (fun j => if j = i then 0 else ContinuousLinearMap.proj j)

theorem project_apply (z : E d) : project i z = Function.update z i 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [project]
  · simp [project,h,Function.update_of_ne h]

theorem project_sub (z : E d) : z - project i z = z i • normal i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [project,normal]
  · simp [project,normal,h,Ne.symm h]

theorem normal_norm : ‖normal i‖ = 1 := by simp [normal,Pi.norm_single]

theorem project_norm : ‖project i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
  intro j
  by_cases h : j = i
  · simp [project,h]
  · simpa [project,h] using norm_le_pi_norm z j

def mixed (n : ℕ) (j : Fin (n+1)) (k : Fin n) : E d →L[ℂ] E d :=
  if j.succAbove k < j then ContinuousLinearMap.id ℂ (E d) else project i

theorem mixed_norm (n : ℕ) (j : Fin (n+1)) (k : Fin n) : ‖mixed i n j k‖ ≤ 1 := by
  unfold mixed
  split_ifs
  · exact ContinuousLinearMap.norm_id_le
  · exact project_norm i

def term (n : ℕ) (A : ContinuousMultilinearMap ℂ (fun _ : Fin (n+1) => E d) ℂ)
    (j : Fin (n+1)) : ContinuousMultilinearMap ℂ (fun _ : Fin n => E d) ℂ :=
  (A.curryMid j (normal i)).compContinuousLinearMap (mixed i n j)

theorem term_apply (n : ℕ)
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin (n+1) => E d) ℂ) (j : Fin (n+1))
    (v : Fin n → E d) :
    term i n A j v = A (j.insertNth (normal i)
      (fun k => if j.succAbove k < j then v k else project i (v k))) := by
  change A (j.insertNth (normal i) (fun k => mixed i n j k (v k))) = _
  have hv : (fun k : Fin n => mixed i n j k (v k)) =
      (fun k => if j.succAbove k < j then v k else project i (v k)) := by
    funext k
    unfold mixed
    split_ifs <;> rfl
  rw [hv]

theorem term_norm (n : ℕ)
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin (n+1) => E d) ℂ) (j : Fin (n+1)) :
    ‖term i n A j‖ ≤ ‖A‖ := by
  calc
    ‖term i n A j‖ ≤ ‖A.curryMid j (normal i)‖ * ∏ k : Fin n, ‖mixed i n j k‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖A‖ * 1 := by
      gcongr
      · calc
          ‖A.curryMid j (normal i)‖ ≤ ‖A.curryMid j‖ * ‖normal i‖ :=
            (A.curryMid j).le_opNorm (normal i)
          _ = ‖A‖ := by rw [ContinuousMultilinearMap.norm_curryMid,normal_norm,mul_one]
      · exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun k _ => mixed_norm i n j k)
    _ = ‖A‖ := mul_one _

def coefficient (n : ℕ)
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin (n+1) => E d) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => E d) ℂ := ∑ j, term i n A j

theorem coefficient_norm (n : ℕ)
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin (n+1) => E d) ℂ) :
    ‖coefficient i n A‖ ≤ (n+1 : ℕ) * ‖A‖ := by
  calc
    ‖coefficient i n A‖ ≤ ∑ j : Fin (n+1), ‖term i n A j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (n+1), ‖A‖ := Finset.sum_le_sum (fun j _ => term_norm i n A j)
    _ = (n+1 : ℕ) * ‖A‖ := by simp

end CodexAIGC.CoordinateDivisionCoefficients
