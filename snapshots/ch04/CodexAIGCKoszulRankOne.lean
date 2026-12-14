import CodexAIGCSymmetricPowerUniversal

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CodexAIGC.KoszulRankOne

variable {R : Type} [CommRing R]

private def multiply (a : ℕ) : SymmetricPower R (Fin a) R →ₗ[R] R :=
  SymmetricPowerUniversal.lift (MultilinearMap.mkPiAlgebra R (Fin a) R) (by
    intro e v
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl))

private theorem multiply_pure (a : ℕ) (v : Fin a → R) :
    multiply a (SymmetricPower.tprod R v) = ∏ i, v i := by
  rw [multiply, SymmetricPowerUniversal.lift_tprod, MultilinearMap.mkPiAlgebra_apply]

/-- The symmetric power of the rank-one free module is its coefficient ring,
with the generator given by the symmetric tensor of units. -/
def symmetricEquiv (a : ℕ) : SymmetricPower R (Fin a) R ≃ₗ[R] R := by
  let unit := SymmetricPower.tprod R (fun _ : Fin a => (1 : R))
  let h := LinearMap.toSpanSingleton R _ unit
  refine LinearEquiv.ofLinear (multiply a) h ?_ ?_
  · apply LinearMap.ext
    intro s
    change multiply a (s • unit) = s
    rw [map_smul]
    simp only [unit, multiply_pure, Finset.prod_const_one, smul_eq_mul, mul_one]
  · apply SymmetricPowerMap.linearMap_ext
    intro v
    change multiply a (SymmetricPower.tprod R v) • unit = SymmetricPower.tprod R v
    rw [multiply_pure]
    exact congrArg (fun g : MultilinearMap R (fun _ : Fin a => R) (SymmetricPower R (Fin a) R) =>
      g v) (MultilinearMap.mkPiRing_apply_one_eq_self (SymmetricPower.tprod R))

theorem symmetricEquiv_pure (a : ℕ) (v : Fin a → R) :
    symmetricEquiv a (SymmetricPower.tprod R v) = ∏ i, v i :=
  multiply_pure a v

#print axioms symmetricEquiv
#print axioms symmetricEquiv_pure

end CodexAIGC.KoszulRankOne


