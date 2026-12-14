import CodexAIGCLogarithmicCoordinateFrame
import CodexAIGCAlternatingCoordinateExpansion
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.LogarithmicFrameDetermination

open CoordinateDivisionCoefficients LogarithmicCoordinateFrame

variable {d p : ℕ}

private def scale (K : Finset (Fin d)) (z : E d) (j : Fin d) : ℂ :=
  if j ∈ K then z j else 1

private theorem scale_ne_zero (K : Finset (Fin d)) (z : E d)
    (hz : ∀ j ∈ K, z j ≠ 0) (j : Fin d) : scale K z j ≠ 0 := by
  by_cases hj : j ∈ K
  · simpa only [scale, if_pos hj] using hz j hj
  · simp [scale, hj]

/-- Away from the divisor, the logarithmic frame is a basis obtained
from the ordinary coordinate basis by diagonal scaling. -/
def frameChange (K : Finset (Fin d)) (z : E d) (hz : ∀ j ∈ K, z j ≠ 0) :
    E d ≃ₗ[ℂ] E d where
  toFun v j := scale K z j * v j
  invFun w j := (scale K z j)⁻¹ * w j
  left_inv v := by
    funext j
    change (scale K z j)⁻¹ * (scale K z j * v j) = v j
    rw [← mul_assoc, inv_mul_cancel₀ (scale_ne_zero K z hz j), one_mul]
  right_inv w := by
    funext j
    change scale K z j * ((scale K z j)⁻¹ * w j) = w j
    rw [← mul_assoc, mul_inv_cancel₀ (scale_ne_zero K z hz j), one_mul]
  map_add' v w := by
    funext j
    exact mul_add _ _ _
  map_smul' c v := by
    funext j
    exact mul_left_comm _ _ _

theorem frameChange_normal (K : Finset (Fin d)) (z : E d)
    (hz : ∀ j ∈ K, z j ≠ 0) (i : Fin d) :
    frameChange K z hz (normal i) = frame K i z := by
  funext j
  rw [frame_eq_smul]
  change scale K z j * normal i j = scale K z i * normal i j
  by_cases h : j = i
  · subst j
    rfl
  · simp only [normal, Pi.single_eq_of_ne h, mul_zero]

/-- Equality on sorted logarithmic frame tuples determines the original form. -/
theorem ext_from_frame (K : Finset (Fin d)) (z : E d) (hz : ∀ j ∈ K, z j ≠ 0)
    {a b : Form d p}
    (h : ∀ J : AlternatingCoordinateExpansion.SortedIndex d p,
      a (fun j => frame K (J.val j) z) = b (fun j => frame K (J.val j) z)) :
    a = b := by
  let L := (frameChange K z hz).toContinuousLinearEquiv
  let a' := a.compContinuousLinearMap L.toContinuousLinearMap
  let b' := b.compContinuousLinearMap L.toContinuousLinearMap
  have hchange (i : Fin d) : L (normal i) = frame K i z :=
    frameChange_normal K z hz i
  have he (v : Fin p → E d) : a' v = b' v := by
    change a'.toAlternatingMap v = b'.toAlternatingMap v
    rw [AlternatingCoordinateExpansion.sorted_expansion,
      AlternatingCoordinateExpansion.sorted_expansion]
    apply Finset.sum_congr rfl
    intro J _
    have hbasis : (fun j : Fin p => L (Pi.single (J.val j) 1)) =
        fun j => frame K (J.val j) z := funext (fun j => hchange (J.val j))
    change a (fun j => L (Pi.single (J.val j) 1)) * _ =
      b (fun j => L (Pi.single (J.val j) 1)) * _
    rw [hbasis, h J]
  ext v
  simpa only [a', b', ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, Function.comp_def]
    using he (fun j => L.symm (v j))

#print axioms frameChange_normal
#print axioms ext_from_frame

end CodexAIGC.LogarithmicFrameDetermination
