import CodexAIGCAlternatingSnocExt
import CodexAIGCRightAlternatingWedge
import CodexAIGCComplexAlternatingWedge

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace CodexAIGC.RightWedgeAlternatize
open ContinuousAlternatingMap ComplexAlternatingWedge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

def one (l : E →L[ℂ] ℂ) : Alt 1 E := ofSubsingleton ℂ E ℂ (0 : Fin 1) l
theorem one_apply (l : E →L[ℂ] ℂ) (v : Fin 1 → E) : one l v = l (v 0) := rfl

theorem alt_kernel {p : ℕ} (a : Alt p E) (l : E →L[ℂ] ℂ)
    (v : Fin (p+1) → E) (hv : ∀ i, l (v i) = 0) :
    alternatizeUncurryFin (l.smulRight a) v = 0 := by
  rw [alternatizeUncurryFin_apply]
  apply Finset.sum_eq_zero
  intro i hi
  change (-1 : ℤ)^i.val • (l (v i) * a (i.removeNth v)) = 0
  rw [hv i,zero_mul,smul_zero]

theorem wedge_kernel {p : ℕ} (a : Alt p E) (l : E →L[ℂ] ℂ)
    (v : Fin (p+1) → E) (hv : ∀ i, l (v i) = 0) :
    wedge a (one l) v = 0 := by
  rw [wedge_apply]
  simp only [one_apply,hv,mul_zero,Finset.sum_const_zero]

theorem alt_snoc {p : ℕ} (a : Alt p E) (l : E →L[ℂ] ℂ)
    (v : Fin p → E) (w : E) (hv : ∀ i, l (v i) = 0) :
    alternatizeUncurryFin (l.smulRight a) (Fin.snoc v w) =
      (-1 : ℂ)^p * l w * a v := by
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_castSucc]
  have hz : (∑ i : Fin p, (-1 : ℤ)^i.castSucc.val •
      (l.smulRight a) ((Fin.snoc v w : Fin (p+1) → E) i.castSucc)
        (i.castSucc.removeNth (Fin.snoc v w : Fin (p+1) → E))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    change (-1 : ℤ)^i.castSucc.val •
      (l ((Fin.snoc v w : Fin (p+1) → E) i.castSucc) * a (i.castSucc.removeNth (Fin.snoc v w : Fin (p+1) → E))) = 0
    rw [Fin.snoc_castSucc,hv i,zero_mul,smul_zero]
  rw [hz,zero_add]
  change (-1 : ℤ)^p • (l ((Fin.snoc v w : Fin (p+1) → E) (Fin.last p)) *
    a ((Fin.last p).removeNth (Fin.snoc v w : Fin (p+1) → E))) = _
  simp only [Fin.snoc_last,Fin.removeNth_last,Fin.init_snoc,zsmul_eq_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc]

theorem wedge_eq {p : ℕ} (a : Alt p E) (l : E →L[ℂ] ℂ) :
    wedge a (one l) = (-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a) := by
  by_cases hl : l = 0
  · ext v
    have hv : ∀ i : Fin (p+1), l (v i) = 0 := by intro i; rw [hl]; rfl
    rw [wedge_kernel a l v hv,ContinuousAlternatingMap.smul_apply,alt_kernel a l v hv,smul_zero]
  have he : ∃ v : E, l v ≠ 0 := by
    by_contra! h
    apply hl
    ext v
    exact h v
  obtain ⟨v,hv⟩ := he
  let w := (l v)⁻¹ • v
  have hw : l w = 1 := by simp only [w,map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  let b := wedge a (one l) - (-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a)
  have hb : b.toAlternatingMap = 0 := by
    apply AlternatingSnocExt.eq_zero b.toAlternatingMap l.toLinearMap w hw
    · intro u hu
      change wedge a (one l) u - ((-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a)) u = 0
      rw [wedge_kernel a l u hu,ContinuousAlternatingMap.smul_apply,alt_kernel a l u hu,smul_zero,sub_zero]
    · intro u hu
      have hsw := RightAlternatingWedge.wedge_snoc p a (one l) l (fun t => rfl) u w hu
        (wedge a (one l)) (wedge_apply a (one l))
      change wedge a (one l) (Fin.snoc u w) -
        ((-1 : ℂ)^p • alternatizeUncurryFin (l.smulRight a)) (Fin.snoc u w) = 0
      rw [hsw,ContinuousAlternatingMap.smul_apply,alt_snoc a l u w hu,hw,mul_one]
      simp only [smul_eq_mul,mul_one]
      change a u - (-1 : ℂ)^p * ((-1 : ℂ)^p * a u) = 0
      have hs : (-1 : ℂ)^p * (-1 : ℂ)^p = 1 := by
        rw [← pow_add,← two_mul,pow_mul]
        norm_num
      rw [← mul_assoc,hs,one_mul,sub_self]
  ext u
  exact sub_eq_zero.mp (congrArg (fun t : E [⋀^Fin (p+1)]→ₗ[ℂ] ℂ => t u) hb)

end CodexAIGC.RightWedgeAlternatize
