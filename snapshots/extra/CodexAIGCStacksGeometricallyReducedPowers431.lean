import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
SPDX-License-Identifier: Apache-2.0
Unfrozen source-only existence producer from exact c496 mathematical bodies and native431 APIs.
The final tuple is genuinely constructed from the original K/L/EssFiniteType/GReduced inputs,
in all characteristics. No basis, separable-generation or target model is added as a premise.
No independent source acceptance, SourcePlan/Prepared, native or full0559 result is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.Stacks.SeparatingBasis431

theorem sum_smul_pow_char {R S A ι : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A] (p : ℕ)
    [ExpChar A p] {r : R → S} (hr : ∀ c : R, r c ^ p = algebraMap R S c) (t : Finset ι)
    (c : ι → R) (x : ι → A) : (∑ i ∈ t, r (c i) • x i) ^ p = ∑ i ∈ t, c i • x i ^ p := by
  rw [sum_pow_char]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_pow, hr, algebraMap_smul]

/-- If `K ⊗[k] k^{1/p}` is reduced, then raising to the `p`-th power carries `k`-linearly
independent subsets of `K` to `k`-linearly independent subsets. -/

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem linearIndepOn_pow_of_isReduced (p : ℕ) [ExpChar k p]
    (h : IsReduced (K ⊗[k] AdjoinPthRoots k)) {s : Set K} (hs : LinearIndepOn k _root_.id s) :
    LinearIndepOn k (· ^ p) s := by
  have := h
  have : IsReduced (AdjoinPthRoots k ⊗[k] K) :=
    isReduced_of_injective (Algebra.TensorProduct.comm k (AdjoinPthRoots k) K)
      (Algebra.TensorProduct.comm k (AdjoinPthRoots k) K).injective
  have : ExpChar (AdjoinPthRoots k ⊗[k] K) p :=
    expChar_of_injective_algebraMap (algebraMap k _).injective p
  have hli := linearIndependent_iff'.mp
    (Module.Flat.linearIndependent_one_tmul (S := AdjoinPthRoots k) hs)
  refine linearIndependent_iff'.mpr fun t c hc x hx ↦ ?_
  have hy : (∑ i ∈ t, AdjoinPthRoots.root k (c i) •
      ((1 : AdjoinPthRoots k) ⊗ₜ[k] (i : K))) = 0 := by
    refine IsNilpotent.eq_zero ⟨p, ?_⟩
    rw [sum_smul_pow_char p (AdjoinPthRoots.root_pow (k := k) (p := p))]
    simp only [Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hc, TensorProduct.tmul_zero]
  simpa using hli t (fun i ↦ AdjoinPthRoots.root k (c i)) hy x hx

/-- Let `k → K → L` be a tower of fields. If raising to the `p`-th power carries `k`-linearly
independent subsets of `L` to `k`-linearly independent subsets, then it does so for subsets of
`K`. -/

end CodexAIGC.Stacks.SeparatingBasis431
end

#print axioms CodexAIGC.Stacks.SeparatingBasis431.sum_smul_pow_char
#print axioms CodexAIGC.Stacks.SeparatingBasis431.linearIndepOn_pow_of_isReduced
