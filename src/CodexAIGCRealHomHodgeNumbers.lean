import CodexAIGCRealDualHodgeNumbers
import CodexAIGCRealHodgeHom
import CodexAIGCRealTensorHodgeNumbers
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RealHodgeStructure
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

private theorem polynomial_sum_apply {α : Type*} (s : Finset α)
    (f : α → AddMonoidAlgebra ℤ (ℤ × ℤ)) (i : ℤ × ℤ) :
    (∑ a∈s, f a) i = ∑ a∈s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, AddMonoidAlgebra.coe_add, ih]

/-- II-3 for the genuine real tensor product and finite Laurent polynomials. -/
theorem tensor_hodgePolynomial (H : RealHodgeStructure V) (G : RealHodgeStructure U) :
    (H.tensor G).hodgePolynomial = H.hodgePolynomial * G.hodgePolynomial := by
  classical
  apply AddMonoidAlgebra.ext
  intro i
  rcases i with ⟨p,q⟩
  rw [hodgePolynomial_apply]
  unfold hodgePolynomial
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  rw [Finset.sum_comm]
  rw [← Finset.sum_product H.finite_support.toFinset G.finite_support.toFinset
    (fun i : TensorIndex => AddMonoidAlgebra.single (i.1+i.2)
      ((H.hodgeNumber i.1.1 i.1.2 : ℤ)*(G.hodgeNumber i.2.1 i.2.2 : ℤ)))]
  rw [polynomial_sum_apply]
  change ((H.tensor G).hodgeNumber p q : ℤ) = ∑ i∈H.tensorHodgePairs G,
    (AddMonoidAlgebra.single (i.1+i.2)
      ((H.hodgeNumber i.1.1 i.1.2 : ℤ)*(G.hodgeNumber i.2.1 i.2.2 : ℤ))) (p,q)
  rw [tensor_hodgeNumber, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : tensorDegree i = (p,q)
  · have hp : i.1+i.2=(p,q) := hi
    simp [hi,hp]
  · have hp : i.1+i.2 ≠ (p,q) := hi
    simp [hi,hp]

/-- Real linear transport preserves actual component dimensions. -/
theorem transport_hodgeNumber (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) (p q : ℤ) :
    (H.transport e).hodgeNumber p q = H.hodgeNumber p q := by
  exact (Submodule.equivMapOfInjective (e.toLinearMap.baseChange ℂ)
    (e.baseChange ℝ ℂ).injective (H.component (p,q))).finrank_eq.symm

theorem transport_hodgePolynomial (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) :
    (H.transport e).hodgePolynomial = H.hodgePolynomial := by
  ext i
  rcases i with ⟨p,q⟩
  rw [hodgePolynomial_apply, hodgePolynomial_apply, transport_hodgeNumber]

/-- II-4 for the literal actual real Hom, via the genuine real dual-tensor Hom equivalence. -/
theorem hom_hodgePolynomial (H : RealHodgeStructure V) (G : RealHodgeStructure U) :
    (H.hom G).hodgePolynomial = invertHodgePolynomial H.hodgePolynomial * G.hodgePolynomial := by
  rw [hom, transport_hodgePolynomial, tensor_hodgePolynomial, dual_hodgePolynomial]
end CodexAIGC.MixedHodge.RealHodgeStructure
