import CodexAIGCKoszulContraction
import Mathlib.LinearAlgebra.Dimension.LinearMap

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators

namespace CodexAIGC.KoszulEuler

universe u v
variable {R : Type} [Field R] {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]

/-- Choose a section of the range and a projection onto it. -/
theorem exists_partialInverse (f : M →ₗ[R] N) :
    ∃ g : N →ₗ[R] M, (∀ x, f (g (f x)) = f x) ∧ ∀ y, g (f (g y)) = g y := by
  let P := LinearMap.range f
  obtain ⟨r, hr⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have h₁ (z : P) : r z.val = z := LinearMap.congr_fun hr z
  have h₂ (z : P) : f (s z) = z.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs z)
  refine ⟨s.comp r, ?_, ?_⟩
  · intro x
    change f (s (r (f x))) = f x
    exact (h₂ (r (f x))).trans (congrArg Subtype.val (h₁ (f.rangeRestrict x)))
  · intro y
    change s (r (f (s (r y)))) = s (r y)
    rw [h₂, h₁]

private theorem symmetric_remove_prepend (a : ℕ) (v : Fin (a+1) → M) (i : Fin (a+1)) :
    SymmetricPower.tprod R (Fin.cons (v i) (i.removeNth v)) = SymmetricPower.tprod R v := by
  let u : Fin (a+1) → M := Fin.cons (v i) (i.removeNth v)
  have h : u ∘ i.cycleRange = v := by
    rw [show u = Fin.cons (v i) (i.removeNth v) from rfl, Fin.cons_comp_cycleRange,
      Fin.insertNth_self_removeNth]
  exact (SymmetricPower.tprod_equiv (R := R) i.cycleRange u).symm.trans
    (congrArg (SymmetricPower.tprod R) h)

private theorem exterior_remove_prepend (q : ℕ) (y : Fin (q+1) → N) (i : Fin (q+1)) :
    (-1 : ℤ) ^ (i : ℕ) • exteriorPower.ιMulti R (q+1) (Fin.cons (y i) (i.removeNth y)) =
      exteriorPower.ιMulti R (q+1) y := by
  have h := (exteriorPower.ιMulti R (q+1)).map_insertNth i (y i) (i.removeNth y)
  rw [Fin.insertNth_self_removeNth] at h
  exact h.symm

private theorem sum_selected {I A : Type*} [Fintype I] [AddCommMonoid A]
    (keep : I → Bool) (x : A) :
    (∑ i : I, if keep i then x else 0) =
      (Finset.univ.filter fun i => keep i).card • x := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const]

set_option maxHeartbeats 350000 in
/-- The Euler operator counts the active factors of a pure generator.
This applies to any partial inverse, with inactive factors killed by
the two endomorphisms. -/
theorem cartan_eigen_pure (f : M →ₗ[R] N) (g : N →ₗ[R] M) (a q : ℕ)
    (v : Fin (a+1) → M) (y : Fin (q+1) → N) (I : Fin (a+1) → Bool) (J : Fin (q+1) → Bool)
    (hv : ∀ i, g (f (v i)) = if I i then v i else 0)
    (hy : ∀ j, f (g (y j)) = if J j then y j else 0) :
    let z := SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R (q+1) y
    SymmetricExteriorDifferential.d f (a+1) q (KoszulContraction.contract g (a+1) q z) +
      KoszulContraction.contract g a (q+1) (SymmetricExteriorDifferential.d f a (q+1) z) =
      ((Finset.univ.filter fun i => I i).card + (Finset.univ.filter fun j => J j).card) • z := by
  classical
  dsimp only
  rw [KoszulContraction.cartan_pure]
  let s := SymmetricPower.tprod R v
  let w := exteriorPower.ιMulti R (q+1) y
  let T := (TensorProduct.mk R (SymmetricPower R (Fin (a+1)) M) (⋀[R]^(q+1) N)) s
  have hs (i : Fin (a+1)) :
      SymmetricPower.tprod R (Fin.cons (g (f (v i))) (i.removeNth v)) ⊗ₜ[R] w =
        if I i then s ⊗ₜ[R] w else 0 := by
    rw [hv]
    split_ifs
    · rw [symmetric_remove_prepend]
    · have hz : SymmetricPower.tprod R (Fin.cons (0 : M) (i.removeNth v)) = 0 :=
        (SymmetricPower.tprod R).map_coord_zero (0 : Fin (a+1)) rfl
      rw [hz, TensorProduct.zero_tmul]
  have hw (j : Fin (q+1)) :
      (-1 : ℤ) ^ (j : ℕ) •
        (s ⊗ₜ[R] exteriorPower.ιMulti R (q+1) (Fin.cons (f (g (y j))) (j.removeNth y))) =
        if J j then s ⊗ₜ[R] w else 0 := by
    rw [hy]
    split_ifs
    · change (-1 : ℤ) ^ (j : ℕ) • T (exteriorPower.ιMulti R (q+1)
        (Fin.cons (y j) (j.removeNth y))) = T w
      rw [← map_zsmul T, exterior_remove_prepend]
    · have hz : exteriorPower.ιMulti R (q+1) (Fin.cons (0 : N) (j.removeNth y)) = 0 :=
        (exteriorPower.ιMulti R (q+1)).map_coord_zero 0 rfl
      rw [hz, TensorProduct.tmul_zero, zsmul_zero]
  simp only [hs, hw, sum_selected, add_nsmul, s, w]

end CodexAIGC.KoszulEuler

#print axioms CodexAIGC.KoszulEuler.exists_partialInverse
#print axioms CodexAIGC.KoszulEuler.cartan_eigen_pure
