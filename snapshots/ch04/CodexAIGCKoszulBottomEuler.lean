import CodexAIGCKoszulContraction
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators

namespace CodexAIGC.KoszulBottomEuler

variable {R : Type} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private theorem contract_one (g : N →ₗ[R] M) (a : ℕ) (v : Fin a → M)
    (z : Fin 1 → N) (y : Fin 0 → N) :
    KoszulContraction.contract g a 0
      (SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R 1 z) =
      SymmetricPower.tprod R (Fin.cons (g (z 0)) v) ⊗ₜ[R] exteriorPower.ιMulti R 0 y := by
  rw [KoszulContraction.contract_pure, Finset.sum_eq_single (0 : Fin (0+1))]
  · have h : (0 : Fin (0+1)).removeNth z = y := Subsingleton.elim _ _
    simp only [Fin.val_zero, pow_zero, one_zsmul, h]
  · intro j _ hj
    exact (hj (Fin.ext (by omega))).elim
  · simp

/-- In exterior degree zero the Euler operator acts through the symmetric
factors. There is no incoming differential. -/
theorem cartan_pure (f : M →ₗ[R] N) (g : N →ₗ[R] M) (a : ℕ)
    (v : Fin (a+1) → M) (y : Fin 0 → N) :
    KoszulContraction.contract g a 0
      (SymmetricExteriorDifferential.d f a 0
        (SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R 0 y)) =
      ∑ i : Fin (a+1),
        SymmetricPower.tprod R (Fin.cons (g (f (v i))) (i.removeNth v)) ⊗ₜ[R]
          exteriorPower.ιMulti R 0 y := by
  rw [SymmetricExteriorDifferential.d_pure, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact contract_one g a (i.removeNth v) (Fin.cons (f (v i)) y) y

private theorem symmetric_remove_prepend (a : ℕ) (v : Fin (a+1) → M) (i : Fin (a+1)) :
    SymmetricPower.tprod R (Fin.cons (v i) (i.removeNth v)) = SymmetricPower.tprod R v := by
  let u : Fin (a+1) → M := Fin.cons (v i) (i.removeNth v)
  have h : u ∘ i.cycleRange = v := by
    rw [show u = Fin.cons (v i) (i.removeNth v) from rfl, Fin.cons_comp_cycleRange,
      Fin.insertNth_self_removeNth]
  exact (SymmetricPower.tprod_equiv (R := R) i.cycleRange u).symm.trans
    (congrArg (SymmetricPower.tprod R) h)

theorem eigen_pure (f : M →ₗ[R] N) (g : N →ₗ[R] M) (a : ℕ)
    (v : Fin (a+1) → M) (y : Fin 0 → N) (I : Fin (a+1) → Bool)
    (hv : ∀ i, g (f (v i)) = if I i then v i else 0) :
    let z := SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R 0 y
    KoszulContraction.contract g a 0 (SymmetricExteriorDifferential.d f a 0 z) =
      (Finset.univ.filter fun i => I i).card • z := by
  classical
  dsimp only
  rw [cartan_pure, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv]
  split_ifs
  · rw [symmetric_remove_prepend]
  · have hz : SymmetricPower.tprod R (Fin.cons (0 : M) (i.removeNth v)) = 0 :=
      (SymmetricPower.tprod R).map_coord_zero (0 : Fin (a+1)) rfl
    rw [hz, TensorProduct.zero_tmul]

end CodexAIGC.KoszulBottomEuler

#print axioms CodexAIGC.KoszulBottomEuler.eigen_pure
