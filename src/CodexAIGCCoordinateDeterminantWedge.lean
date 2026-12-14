import CodexAIGCAlternatingCoordinateExpansion
import CodexAIGCRightWedgeAlternatize

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.CoordinateDeterminantWedge
open AlternatingCoordinateExpansion ComplexAlternatingWedge ContinuousAlternatingMap
attribute [local instance] Classical.propDecidable

def determinant {d p : ℕ} (J : Fin p → Fin d) : Alt p (E d) := by
  let L : E d →ₗ[ℂ] (Fin p → ℂ) := LinearMap.pi (fun i => (ContinuousLinearMap.proj (J i)).toLinearMap)
  let A := Matrix.detRowAlternating.compLinearMap L
  refine { A with cont := ?_ }
  change Continuous (fun v : Fin p → E d => Matrix.det (fun j i => v j (J i)))
  apply Continuous.matrix_det
  fun_prop

theorem determinant_apply {d p : ℕ} (J : Fin p → Fin d) (v : Fin p → E d) :
    determinant J v = Matrix.det (fun i j => v j (J i)) := by
  change Matrix.det (fun j i => v j (J i)) = _
  exact (Matrix.det_transpose _).symm

theorem determinant_snoc {d p : ℕ} (J : Fin p → Fin d) (i : Fin d)
    (v : Fin p → E d) (hv : ∀ j, v j i = 0) :
    determinant (Fin.snoc J i) (Fin.snoc v (Pi.single i 1)) = determinant J v := by
  rw [determinant_apply, Matrix.det_succ_row _ (Fin.last p), Fin.sum_univ_castSucc]
  have hz : (∑ j : Fin p, (-1 : ℂ)^((Fin.last p).val + j.castSucc.val) *
      (Fin.snoc v (Pi.single i 1) : Fin (p+1) → E d) j.castSucc
        ((Fin.snoc J i : Fin (p+1) → Fin d) (Fin.last p)) *
      Matrix.det (Matrix.submatrix (fun k l => (Fin.snoc v (Pi.single i 1) : Fin (p+1) → E d) l
        ((Fin.snoc J i : Fin (p+1) → Fin d) k))
          (Fin.last p).succAbove j.castSucc.succAbove)) = 0 := by
    simp only [Fin.snoc_castSucc,Fin.snoc_last,hv,mul_zero,zero_mul,Finset.sum_const_zero]
  rw [hz,zero_add]
  have hs : (-1 : ℂ)^(p+p) = 1 := by
    rw [← two_mul,pow_mul]
    norm_num
  simp only [Fin.snoc_last,Pi.single_eq_same,Fin.val_last,hs,one_mul,mul_one,
    Fin.succAbove_last,determinant_apply]
  congr 1
  funext k j
  simp only [Matrix.submatrix_apply,Fin.snoc_castSucc]

theorem wedge_coordinate {d p : ℕ} (J : Fin p → Fin d) (i : Fin d) :
    wedge (determinant J) (RightWedgeAlternatize.one (ContinuousLinearMap.proj i)) =
      determinant (Fin.snoc J i) := by
  let l : E d →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let w : E d := Pi.single i 1
  have hw : l w = 1 := by simp [l,w]
  let a := wedge (determinant J) (RightWedgeAlternatize.one l) - determinant (Fin.snoc J i)
  have ha : a.toAlternatingMap = 0 := by
    apply AlternatingSnocExt.eq_zero a.toAlternatingMap l.toLinearMap w hw
    · intro v hv
      change wedge (determinant J) (RightWedgeAlternatize.one l) v -
        determinant (Fin.snoc J i) v = 0
      rw [RightWedgeAlternatize.wedge_kernel _ l v hv,determinant_apply]
      have hz : Matrix.det (fun k j => v j ((Fin.snoc J i : Fin (p+1) → Fin d) k)) = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last p)
        intro j
        simp only [Fin.snoc_last]
        exact hv j
      rw [hz,sub_self]
    · intro v hv
      change wedge (determinant J) (RightWedgeAlternatize.one l) (Fin.snoc v w) -
        determinant (Fin.snoc J i) (Fin.snoc v w) = 0
      rw [RightAlternatingWedge.wedge_snoc p (determinant J)
        (RightWedgeAlternatize.one l) l (fun u => rfl) v w hv
        _ (wedge_apply _ _),hw,mul_one]
      rw [determinant_snoc J i v hv,sub_self]
  ext v
  exact sub_eq_zero.mp (congrArg (fun b : (E d) [⋀^Fin (p+1)]→ₗ[ℂ] ℂ => b v) ha)

def weighted {d p : ℕ} (s : Fin d → ℂ) (J : Fin p → Fin d) : Alt p (E d) :=
  (∏ j, s (J j)) • determinant J

theorem weighted_apply {d p : ℕ} (s : Fin d → ℂ) (J : Fin p → Fin d)
    (v : Fin p → E d) :
    weighted s J v = Matrix.det (fun i j => s (J i) * v j (J i)) := by
  rw [weighted,ContinuousAlternatingMap.smul_apply,smul_eq_mul,determinant_apply]
  exact (Matrix.det_mul_column _ _).symm

theorem weighted_snoc {d p : ℕ} (s : Fin d → ℂ) (J : Fin p → Fin d) (i : Fin d) :
    wedge (weighted s J) (s i • RightWedgeAlternatize.one (ContinuousLinearMap.proj i)) =
      weighted s (Fin.snoc J i) := by
  rw [weighted,weighted,wedge_smul_left,wedge_smul_right,wedge_coordinate,smul_smul]
  congr 1
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

theorem weighted_zero {d : ℕ} (s : Fin d → ℂ) (J : Fin 0 → Fin d) :
    weighted s J = constOfIsEmpty ℂ (E d) (Fin 0) 1 := by
  ext v
  rw [weighted_apply,Matrix.det_fin_zero]
  rfl

end CodexAIGC.CoordinateDeterminantWedge
