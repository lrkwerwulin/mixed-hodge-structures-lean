import CodexAIGCRealAlternatingSnocExt
import CodexAIGCRealRightAlternatingWedge
import CodexAIGCRealAlternatingRightSwap
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.RealRightWedgeAlternatize
open ContinuousAlternatingMap RealAlternatingRightSwap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def one (l : E →L[ℝ] ℂ) : Alt 1 E := ofSubsingleton ℝ E ℂ (0 : Fin 1) l

theorem one_apply (l : E →L[ℝ] ℂ) (v : Fin 1 → E) : one l v = l (v 0) := rfl

theorem wedge_smul_right {p q : ℕ} (r : ℂ) (a : Alt p E) (b : Alt q E) :
    wedge a (r • b) = r • wedge a b := by
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

theorem real_alt_kernel {p : ℕ} (a : Alt p E) (l : E →L[ℝ] ℝ)
    (v : Fin (p+1) → E) (hv : ∀ i, l (v i) = 0) :
    alternatizeUncurryFin (l.smulRight a) v = 0 := by
  rw [alternatizeUncurryFin_apply]
  apply Finset.sum_eq_zero
  intro i hi
  change (-1 : ℤ)^i.val • (l (v i) • a (i.removeNth v)) = 0
  rw [hv i,zero_smul,smul_zero]

theorem real_wedge_kernel {p : ℕ} (a : Alt p E) (l : E →L[ℝ] ℝ)
    (v : Fin (p+1) → E) (hv : ∀ i, l (v i) = 0) :
    wedge a (one (Complex.ofRealCLM.comp l)) v = 0 := by
  rw [wedge_apply]
  simp only [one_apply,ContinuousLinearMap.comp_apply,hv,Complex.ofRealCLM_apply,
    Complex.ofReal_zero,mul_zero,Finset.sum_const_zero]

theorem real_alt_snoc {p : ℕ} (a : Alt p E) (l : E →L[ℝ] ℝ)
    (v : Fin p → E) (w : E) (hv : ∀ i, l (v i) = 0) :
    alternatizeUncurryFin (l.smulRight a) (Fin.snoc v w) =
      (-1 : ℂ)^p * (l w : ℂ) * a v := by
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_castSucc]
  have hz : (∑ i : Fin p, (-1 : ℤ)^i.castSucc.val •
      (l.smulRight a) ((Fin.snoc v w : Fin (p+1) → E) i.castSucc)
        (i.castSucc.removeNth (Fin.snoc v w : Fin (p+1) → E))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    change (-1 : ℤ)^i.castSucc.val •
      (l ((Fin.snoc v w : Fin (p+1) → E) i.castSucc) •
        a (i.castSucc.removeNth (Fin.snoc v w : Fin (p+1) → E))) = 0
    rw [Fin.snoc_castSucc,hv i,zero_smul,smul_zero]
  rw [hz,zero_add]
  change (-1 : ℤ)^p • (l ((Fin.snoc v w : Fin (p+1) → E) (Fin.last p)) •
    a ((Fin.last p).removeNth (Fin.snoc v w : Fin (p+1) → E))) = _
  simp only [Fin.snoc_last,Fin.removeNth_last,Fin.init_snoc,Complex.real_smul,zsmul_eq_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc]

theorem real_wedge_eq {p : ℕ} (a : Alt p E) (l : E →L[ℝ] ℝ) :
    wedge a (one (Complex.ofRealCLM.comp l)) =
      (-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a) := by
  by_cases hl : l = 0
  · ext v
    have hv : ∀ i : Fin (p+1), l (v i) = 0 := by intro i; rw [hl]; rfl
    rw [real_wedge_kernel a l v hv,ContinuousAlternatingMap.smul_apply,
      real_alt_kernel a l v hv,smul_zero]
  have he : ∃ v : E, l v ≠ 0 := by
    by_contra! h
    apply hl
    ext v
    exact h v
  obtain ⟨v,hv⟩ := he
  let w := (l v)⁻¹ • v
  have hw : l w = 1 := by simp only [w,map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  let b := wedge a (one (Complex.ofRealCLM.comp l)) -
    (-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a)
  have hb : b.toAlternatingMap = 0 := by
    apply RealAlternatingSnocExt.eq_zero b.toAlternatingMap l.toLinearMap w hw
    · intro u hu
      change wedge a (one (Complex.ofRealCLM.comp l)) u -
        ((-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a)) u = 0
      rw [real_wedge_kernel a l u hu,ContinuousAlternatingMap.smul_apply,
        real_alt_kernel a l u hu,smul_zero,sub_zero]
    · intro u hu
      have hu' : ∀ j, (Complex.ofRealCLM.comp l) (u j) = 0 := by
        intro j
        exact congrArg Complex.ofReal (hu j)
      have hsw := RealRightAlternatingWedge.wedge_snoc p a
        (one (Complex.ofRealCLM.comp l)) (Complex.ofRealCLM.comp l) (fun t => rfl)
        u w hu' (wedge a (one (Complex.ofRealCLM.comp l)))
        (wedge_apply a (one (Complex.ofRealCLM.comp l)))
      change wedge a (one (Complex.ofRealCLM.comp l)) (Fin.snoc u w) -
        ((-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a)) (Fin.snoc u w) = 0
      rw [hsw,ContinuousAlternatingMap.smul_apply,real_alt_snoc a l u w hu,hw]
      simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,hw,Complex.ofReal_one,
        smul_eq_mul,mul_one]
      change a u - (-1 : ℂ)^p * ((-1 : ℂ)^p * a u) = 0
      have hs : (-1 : ℂ)^p * (-1 : ℂ)^p = 1 := by
        rw [← pow_add,← two_mul,pow_mul]
        norm_num
      rw [← mul_assoc,hs,one_mul,sub_self]
  ext u
  exact sub_eq_zero.mp (congrArg (fun t : E [⋀^Fin (p+1)]→ₗ[ℝ] ℂ => t u) hb)

theorem wedge_eq {p : ℕ} (a : Alt p E) (l : E →L[ℝ] ℂ) :
    wedge a (one l) = (-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a) := by
  let lr : E →L[ℝ] ℝ := Complex.reCLM.comp l
  let li : E →L[ℝ] ℝ := Complex.imCLM.comp l
  have hOne : one l = one (Complex.ofRealCLM.comp lr) +
      Complex.I • one (Complex.ofRealCLM.comp li) := by
    ext v
    change l (v 0) = ((l (v 0)).re : ℂ) + Complex.I * ((l (v 0)).im : ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (l (v 0))).symm
  have hT : l.smulRight a = lr.smulRight a + Complex.I • li.smulRight a := by
    ext v u
    change l v * a u = ((l v).re : ℂ) * a u + Complex.I * (((l v).im : ℂ) * a u)
    rw [← mul_assoc,← add_mul,mul_comm Complex.I,Complex.re_add_im]
  rw [hOne,wedge_add_right,wedge_smul_right,real_wedge_eq,real_wedge_eq,hT,
    alternatizeUncurryFin_add,alternatizeUncurryFin_smul]
  ext v
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  ring

end CodexAIGC.RealRightWedgeAlternatize
