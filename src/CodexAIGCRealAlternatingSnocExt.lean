import CodexAIGCRealAlternatingKernelCriterion
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.RealAlternatingSnocExt
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem eq_zero {p : ℕ} (a : E [⋀^Fin (p+1)]→ₗ[ℝ] ℂ) (l : E →ₗ[ℝ] ℝ)
    (w : E) (hw : l w = 1)
    (hker : ∀ v : Fin (p+1) → E, (∀ i, l (v i) = 0) → a v = 0)
    (hsnoc : ∀ v : Fin p → E, (∀ i, l (v i) = 0) → a (Fin.snoc v w) = 0) :
    a = 0 := by
  have hcons (v : Fin p → E) (hv : ∀ i, l (v i) = 0) : a (Fin.cons w v) = 0 := by
    have he : (Fin.snoc v w : Fin (p+1) → E) = (Fin.cons w v) ∘ finRotate (p+1) :=
      Fin.snoc_eq_cons_rotate v w
    have hp := a.map_congr_perm (finRotate (p+1)) (v := Fin.cons w v)
    rw [← he,hsnoc v hv,smul_zero] at hp
    exact hp
  apply RealAlternatingKernelCriterion.eq_zero a l w hw hker
  intro v i hv
  rw [← Fin.insertNth_removeNth i w v,a.map_insertNth]
  have hk (j : Fin p) : l (i.removeNth v j) = 0 := hv _ (Fin.succAbove_ne i j)
  change (-1 : ℤ) ^ i.val • a (Fin.cons w (i.removeNth v)) = 0
  rw [hcons _ hk,smul_zero]

end CodexAIGC.RealAlternatingSnocExt
