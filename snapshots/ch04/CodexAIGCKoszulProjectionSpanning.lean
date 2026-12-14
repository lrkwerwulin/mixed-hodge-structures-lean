import CodexAIGCSymmetricPowerMap
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators

namespace CodexAIGC.KoszulProjectionSpanning

variable {R : Type} {M N W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]

private theorem piecewise_eigen {V I : Type*} [AddCommGroup V] [Module R V]
    (P : V →ₗ[R] V) (hP : ∀ v, P (P v) = P v) (v : I → V) (S : Finset I) [DecidableEq I]
    (i : I) :
    let w := S.piecewise (fun j => P (v j)) (fun j => v j - P (v j))
    P (w i) = if decide (i ∈ S) then w i else 0 := by
  classical
  dsimp only
  by_cases h : i ∈ S
  · simp [Finset.piecewise, h, hP]
  · simp [Finset.piecewise, h, map_sub, hP]

set_option maxHeartbeats 330000 in
/-- Split each argument of a symmetric/exterior pure tensor into its image
and kernel parts. The resulting pure tensors test equality of linear maps. -/
theorem linearMap_ext (a q : ℕ) (P : M →ₗ[R] M) (Q : N →ₗ[R] N)
    (hP : ∀ v, P (P v) = P v) (hQ : ∀ y, Q (Q y) = Q y)
    {g h : SymmetricPower R (Fin a) M ⊗[R] (⋀[R]^q N) →ₗ[R] W}
    (he : ∀ (v : Fin a → M) (y : Fin q → N) (I : Fin a → Bool) (J : Fin q → Bool),
      (∀ i, P (v i) = if I i then v i else 0) →
      (∀ j, Q (y j) = if J j then y j else 0) →
      g (SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R q y) =
        h (SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R q y)) :
    g = h := by
  classical
  apply SymmetricPowerMap.tensor_ext
  intro v y
  let v₁ (i : Fin a) := P (v i)
  let v₀ (i : Fin a) := v i - v₁ i
  let y₁ (j : Fin q) := Q (y j)
  let y₀ (j : Fin q) := y j - y₁ j
  have hv : v = v₁ + v₀ := by
    funext i
    change v i = v₁ i + (v i - v₁ i)
    rw [add_comm (v₁ i), sub_add_cancel]
  have hy : y = y₁ + y₀ := by
    funext j
    change y j = y₁ j + (y j - y₁ j)
    rw [add_comm (y₁ j), sub_add_cancel]
  have hvs : SymmetricPower.tprod R v =
      ∑ S : Finset (Fin a), SymmetricPower.tprod R (S.piecewise v₁ v₀) :=
    (congrArg (SymmetricPower.tprod R) hv).trans
      ((SymmetricPower.tprod R).map_add_univ v₁ v₀)
  have hys : exteriorPower.ιMulti R q y =
      ∑ T : Finset (Fin q), exteriorPower.ιMulti R q (T.piecewise y₁ y₀) :=
    (congrArg (exteriorPower.ιMulti R q) hy).trans
      ((exteriorPower.ιMulti R q).toMultilinearMap.map_add_univ y₁ y₀)
  simp only [hvs, hys, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro S _
  exact he _ _ (fun i => decide (i ∈ S)) (fun j => decide (j ∈ T))
    (piecewise_eigen P hP v S) (piecewise_eigen Q hQ y T)

end CodexAIGC.KoszulProjectionSpanning

#print axioms CodexAIGC.KoszulProjectionSpanning.linearMap_ext
