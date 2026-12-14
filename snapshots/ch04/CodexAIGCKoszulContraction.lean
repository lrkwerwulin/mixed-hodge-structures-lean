import CodexAIGCStacksBilinearKoszul
import CodexAIGCSymmetricPowerPrepend
import CodexAIGCSymmetricExteriorDifferential

noncomputable section
set_option autoImplicit false
open scoped TensorProduct BigOperators

namespace CodexAIGC.KoszulContraction

universe u v
variable {R : Type} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]

private def multiply (a : ℕ) : M →ₗ[R] SymmetricPower R (Fin a) M →ₗ[R]
    SymmetricPower R (Fin (a+1)) M where
  toFun := SymmetricPowerPrepend.map a
  map_add' x y := by
    apply SymmetricPowerMap.linearMap_ext
    intro f
    simp only [SymmetricPowerPrepend.map_tprod, LinearMap.add_apply]
    exact congrArg (fun z : MultilinearMap R (fun _ : Fin a => M) _ => z f)
      (map_add (SymmetricPower.tprod R (ι := Fin (a+1)) (M := M)).curryLeft x y)
  map_smul' r x := by
    apply SymmetricPowerMap.linearMap_ext
    intro f
    simp only [SymmetricPowerPrepend.map_tprod, LinearMap.smul_apply, RingHom.id_apply]
    exact congrArg (fun z : MultilinearMap R (fun _ : Fin a => M) _ => z f)
      (map_smul (SymmetricPower.tprod R (ι := Fin (a+1)) (M := M)).curryLeft r x)

/-- The reverse differential is AxiomMath/Stacks's bilinear Koszul map,
with multiplication by the image of the removed exterior factor. -/
def contract (g : N →ₗ[R] M) (a q : ℕ) :
    SymmetricPower R (Fin a) M ⊗[R] (⋀[R]^(q+1) N) →ₗ[R]
      SymmetricPower R (Fin (a+1)) M ⊗[R] (⋀[R]^q N) :=
  (TensorProduct.comm R _ _).toLinearMap.comp
    ((Stacks.ChaoticSite.koszulDifferential ((multiply a).comp g) q).comp
      (TensorProduct.comm R _ _).toLinearMap)

theorem contract_pure (g : N →ₗ[R] M) (a q : ℕ) (f : Fin a → M) (y : Fin (q+1) → N) :
    contract g a q (SymmetricPower.tprod R f ⊗ₜ[R] exteriorPower.ιMulti R (q+1) y) =
      ∑ j : Fin (q+1), (-1 : ℤ) ^ (j : ℕ) •
        (SymmetricPower.tprod R (Fin.cons (g (y j)) f) ⊗ₜ[R] exteriorPower.ιMulti R q
          (j.removeNth y)) := by
  simp only [contract, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    Stacks.ChaoticSite.koszulDifferential_tmul, map_sum, map_zsmul, multiply,
    LinearMap.coe_mk, AddHom.coe_mk, SymmetricPowerPrepend.map_tprod]

private theorem remove_cons {A : Type*} {q : ℕ} (x : A) (y : Fin (q+1) → A)
    (i : Fin (q+1)) :
    Fin.removeNth (α := fun _ : Fin (q+2) => A) i.succ (Fin.cons x y) =
      Fin.cons x (Fin.removeNth (α := fun _ : Fin (q+1) => A) i y) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Fin.removeNth, Fin.succ_succAbove_zero, Fin.cons_zero]
  · simp only [Fin.removeNth, Fin.succ_succAbove_succ, Fin.cons_succ]

theorem contract_cons (g : N →ₗ[R] M) (a q : ℕ) (f : Fin a → M)
    (x : N) (y : Fin (q+1) → N) :
    contract g a (q+1) (SymmetricPower.tprod R f ⊗ₜ[R]
      exteriorPower.ιMulti R (q+2) (Fin.cons x y)) =
      (SymmetricPower.tprod R (Fin.cons (g x) f) ⊗ₜ[R] exteriorPower.ιMulti R (q+1) y) -
      ∑ j : Fin (q+1), (-1 : ℤ) ^ (j : ℕ) •
        (SymmetricPower.tprod R (Fin.cons (g (y j)) f) ⊗ₜ[R] exteriorPower.ιMulti R (q+1)
          (Fin.cons x (j.removeNth y))) := by
  rw [contract_pure, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
    Fin.val_succ, Fin.cons_succ, remove_cons, pow_succ, mul_neg_one, neg_zsmul]

private theorem differential_cons (f : M →ₗ[R] N) (a q : ℕ) (x : M)
    (v : Fin (a+1) → M) (y : Fin q → N) :
    SymmetricExteriorDifferential.d f (a+1) q
      (SymmetricPower.tprod R (Fin.cons x v) ⊗ₜ[R] exteriorPower.ιMulti R q y) =
      (SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R (q+1) (Fin.cons (f x) y)) +
      ∑ i : Fin (a+1),
        SymmetricPower.tprod R (Fin.cons x (i.removeNth v)) ⊗ₜ[R]
          exteriorPower.ιMulti R (q+1) (Fin.cons (f (v i)) y) := by
  rw [SymmetricExteriorDifferential.d_pure, Fin.sum_univ_succ]
  simp only [← Fin.removeNth_apply, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero,
    Fin.cons_succ, remove_cons]

private theorem distribute_zsmul {I A : Type*} [AddCommGroup A]
    (s : Finset I) (r : ℤ) (v : I → A) : r • (∑ i ∈ s, v i) = ∑ i ∈ s, r • v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, zsmul_add, ih, Finset.sum_insert hi]

/-- On a pure tensor, the anticommutator replaces one symmetric factor by
`g ∘ f` or one exterior factor by `f ∘ g`. -/
theorem cartan_pure (f : M →ₗ[R] N) (g : N →ₗ[R] M) (a q : ℕ)
    (v : Fin (a+1) → M) (y : Fin (q+1) → N) :
    let z := SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R (q+1) y
    SymmetricExteriorDifferential.d f (a+1) q (contract g (a+1) q z) +
      contract g a (q+1) (SymmetricExteriorDifferential.d f a (q+1) z) =
      (∑ i : Fin (a+1), SymmetricPower.tprod R (Fin.cons (g (f (v i))) (i.removeNth v)) ⊗ₜ[R]
        exteriorPower.ιMulti R (q+1) y) +
      ∑ j : Fin (q+1), (-1 : ℤ) ^ (j : ℕ) •
        (SymmetricPower.tprod R v ⊗ₜ[R] exteriorPower.ιMulti R (q+1)
          (Fin.cons (f (g (y j))) (j.removeNth y))) := by
  dsimp only
  rw [contract_pure, SymmetricExteriorDifferential.d_pure f a (q+1)]
  have hremove (i : Fin (a+1)) :
      Fin.removeNth (α := fun _ : Fin (a+1) => M) i v =
        (fun j : Fin a => v (i.succAbove j)) := rfl
  simp only [map_sum, map_zsmul, differential_cons, contract_cons, zsmul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, distribute_zsmul, hremove]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (q+1))))]
  abel

end CodexAIGC.KoszulContraction

#print axioms CodexAIGC.KoszulContraction.contract_pure
#print axioms CodexAIGC.KoszulContraction.contract_cons
#print axioms CodexAIGC.KoszulContraction.cartan_pure
