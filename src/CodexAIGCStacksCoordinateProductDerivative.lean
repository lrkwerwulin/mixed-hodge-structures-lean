import CodexAIGCStacksKoszul
import CodexAIGCCoordinatePoleIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
namespace CodexAIGC.StacksCoordinateProductDerivative
open AlternatingCoordinateExpansion CoordinatePoleIdentity
attribute [local instance] Classical.propDecidable

def cofactor {d : ℕ} (S : Finset (Fin d)) (z : E d) (i : Fin d) : ℂ :=
  if i ∈ S then product (S.erase i) z else 0

/-- The actual derivative of the coordinate product is the Stacks Koszul functional
of its cofactors. This connects the reused result to the analytic coordinate model. -/
theorem derivative_eq {d : ℕ} (S : Finset (Fin d)) (z v : E d) :
    fderiv ℂ (product S) z v = Stacks.Koszul.seqDual (cofactor S z) v := by
  have hd : HasFDerivAt (product S)
      (∑ i ∈ S, product (S.erase i) z • (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ)) z := by
    exact HasFDerivAt.finsetProd (u := S) (g := fun i (w : E d) => w i)
      (g' := fun i => (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ))
      (fun i _ => (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).hasFDerivAt)
  rw [hd.fderiv, Stacks.Koszul.seqDual_apply]
  have hu : (∑ i ∈ S, v i * cofactor S z i) = ∑ i : Fin d, v i * cofactor S z i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp only [cofactor, if_neg hi, mul_zero]
  rw [← hu]
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [cofactor, if_pos hi, mul_comm]

theorem cofactor_other_zero {d : ℕ} (S : Finset (Fin d)) (z : E d)
    (i : Fin d) (hi : i ∈ S) (hzi : z i = 0) (j : Fin d) (hji : j ≠ i) :
    cofactor S z j = 0 := by
  by_cases hj : j ∈ S
  · rw [cofactor, if_pos hj]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm,hi⟩) hzi
  · exact if_neg hj

theorem derivative_on_hyperplane {d : ℕ} (S : Finset (Fin d)) (z : E d)
    (i : Fin d) (hi : i ∈ S) (hzi : z i = 0) :
    fderiv ℂ (product S) z =
      product (S.erase i) z • (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ) := by
  ext v
  rw [derivative_eq, Stacks.Koszul.seqDual_apply]
  have hs : (∑ j : Fin d, v j * cofactor S z j) = v i * cofactor S z i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [cofactor_other_zero S z i hi hzi j hji,mul_zero]
    · intro hi'
      exact False.elim (hi' (Finset.mem_univ i))
  rw [hs]
  simp only [cofactor,if_pos hi,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,mul_comm]

end CodexAIGC.StacksCoordinateProductDerivative
