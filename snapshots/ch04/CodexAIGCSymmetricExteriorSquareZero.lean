import CodexAIGCSymmetricExteriorDifferential
import CodexAIGCFinDoubleDeletion

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators
namespace CodexAIGC.SymmetricExteriorDifferential
universe u v
variable {R : Type} [CommRing R]
  {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]

theorem d_d_tmul (u : M →ₗ[R] N) (a q : ℕ) (f : Fin (a+2) → M) (z : ⋀[R]^q N) :
    d u a (q+1) (d u (a+1) q (SymmetricPower.tprod R f ⊗ₜ[R] z)) = 0 := by
  simp only [d_tmul,map_sum]
  apply FinDoubleDeletion.sum_cancel
  intro i j
  have hf : (fun k => f ((i.succAbove j).succAbove ((j.predAbove i).succAbove k))) =
      (fun k : Fin a => f (i.succAbove (j.succAbove k))) := by
    funext k
    rw [FinDoubleDeletion.delete_swap]
  rw [hf,Fin.succAbove_succAbove_predAbove,ExteriorPowerPrepend.prepend_anticomm,
    TensorProduct.tmul_neg,neg_add_cancel]

theorem d_comp_d (u : M →ₗ[R] N) (a q : ℕ) :
    (d u a (q+1)).comp (d u (a+1) q) = 0 := by
  apply SymmetricPowerMap.tensor_ext
  intro f g
  exact d_d_tmul u a q f (exteriorPower.ιMulti R q g)

end CodexAIGC.SymmetricExteriorDifferential
