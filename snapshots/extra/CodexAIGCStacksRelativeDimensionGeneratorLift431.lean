import CodexAIGCStacksRelativeDimensionLocalization431
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.RingTheory.RingHom.Finite

/-!
SPDX-License-Identifier: Apache-2.0

The actual normalization-generator lift in fixed-c496 Stacks 00QE.
Every generator of the native fiber kappa(p) tensor_R A is lifted to the
original A after multiplication by a unit of the original residue field.
The unit factors are not discarded: an actual polynomial AlgEquiv, with
explicit inverse, transports injectivity and module-finiteness of aeval.

The given finite/injective normalization of the original fiber is a legitimate
input from the separate exact-number-of-variables normalization producer.
Finiteness of the lifted aeval is a conclusion proved here, not an assumption.
This source-only packet does not prove the later residue-field descent, the
quasi-finite-locus assembly, or all of 00QE/0520/057K/057L.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace CodexAIGC.Stacks.RelativeDimensionGeneratorLift431

/-- Scaling each variable by its own nonzero coefficient is a genuine
automorphism of the same polynomial K-algebra, with the reciprocal scaling
as its inverse. -/
def variableRescaleAlgEquiv {K : Type*} [Field K] {n : ℕ}
    (c : Fin n → K) (hc : ∀ i, IsUnit (c i)) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K := by
  let f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i => MvPolynomial.C (c i) * MvPolynomial.X i
  let g : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i
  have hne : ∀ i, c i ≠ 0 := fun i => (hc i).ne_zero
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    change (MvPolynomial.aeval fun i => MvPolynomial.C (c i) * MvPolynomial.X i)
      ((MvPolynomial.aeval fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)
        (MvPolynomial.X i)) = MvPolynomial.X i
    rw [MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
      inv_mul_cancel₀ (hne i), MvPolynomial.C_1, one_mul]
  · apply MvPolynomial.algHom_ext
    intro i
    change (MvPolynomial.aeval fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)
      ((MvPolynomial.aeval fun i => MvPolynomial.C (c i) * MvPolynomial.X i)
        (MvPolynomial.X i)) = MvPolynomial.X i
    rw [MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
      mul_inv_cancel₀ (hne i), MvPolynomial.C_1, one_mul]

/-- The forward map is the literal evaluation at C(c_i) X_i. -/
theorem variableRescaleAlgEquiv_toAlgHom {K : Type*} [Field K] {n : ℕ}
    (c : Fin n → K) (hc : ∀ i, IsUnit (c i)) :
    (variableRescaleAlgEquiv c hc).toAlgHom =
      MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i) := rfl

/-- Evaluation at the scaled original generators factors through that actual
automorphism of the same polynomial ring. -/
theorem aeval_unit_smul_eq_comp {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (z : Fin n → A) (c : Fin n → K) (hc : ∀ i, IsUnit (c i)) :
    (MvPolynomial.aeval (fun i => c i • z i) : MvPolynomial (Fin n) K →ₐ[K] A) =
      (MvPolynomial.aeval z).comp (variableRescaleAlgEquiv c hc).toAlgHom := by
  rw [variableRescaleAlgEquiv_toAlgHom, MvPolynomial.comp_aeval]
  congr 1
  funext i
  change c i • z i = (MvPolynomial.aeval z) (MvPolynomial.C (c i) * MvPolynomial.X i)
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]

/-- Both injectivity and module-finiteness are transported along the actual
rescaling equivalence.  The finite input concerns the old aeval, not the new one. -/
theorem finite_injective_aeval_unit_smul {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (z : Fin n → A) (c : Fin n → K) (hc : ∀ i, IsUnit (c i))
    (hinj : Function.Injective (MvPolynomial.aeval z : MvPolynomial (Fin n) K →ₐ[K] A))
    (hfin : (MvPolynomial.aeval z : MvPolynomial (Fin n) K →ₐ[K] A).Finite) :
    Function.Injective
      (MvPolynomial.aeval (fun i => c i • z i) : MvPolynomial (Fin n) K →ₐ[K] A) ∧
      (MvPolynomial.aeval (fun i => c i • z i) : MvPolynomial (Fin n) K →ₐ[K] A).Finite := by
  have heq := aeval_unit_smul_eq_comp z c hc
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hinj.comp (variableRescaleAlgEquiv c hc).injective
  · rw [heq]
    exact RingHom.Finite.comp hfin
      (RingHom.Finite.of_surjective (variableRescaleAlgEquiv c hc).toAlgHom.toRingHom
        (variableRescaleAlgEquiv c hc).surjective)

/-- Lift the actual Fin n normalization generators of the original fiber back
to the original A.  Their coefficient units are retained, and the aeval of their
actual fiber images is proved finite and injective by the rescaling equivalence.
No Noetherian, Henselian, domain or desired-quasi-finite hypothesis is introduced. -/
theorem exists_finite_injective_fiber_generator_lift
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (p : Ideal R) [p.IsPrime] {n : ℕ} (z : Fin n → p.Fiber A)
    (hinj : Function.Injective (MvPolynomial.aeval z :
      MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber A))
    (hfin : (MvPolynomial.aeval z :
      MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber A).Finite) :
    ∃ (y : Fin n → A) (c : Fin n → p.ResidueField),
      (∀ i, IsUnit (c i)) ∧
      (∀ i, RelativeDimensionLocalization431.fiberMap R A p (y i) = c i • z i) ∧
      Function.Injective (MvPolynomial.aeval
        (fun i => RelativeDimensionLocalization431.fiberMap R A p (y i)) :
          MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber A) ∧
      (MvPolynomial.aeval (fun i => RelativeDimensionLocalization431.fiberMap R A p (y i)) :
        MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber A).Finite := by
  classical
  choose y c hc hy using fun i : Fin n =>
    RelativeDimensionLocalization431.exists_fiberMap_eq_unit_smul R A p (z i)
  refine ⟨y, c, hc, hy, ?_⟩
  have hvals : (fun i => RelativeDimensionLocalization431.fiberMap R A p (y i)) =
      (fun i => c i • z i) := funext hy
  rw [hvals]
  exact finite_injective_aeval_unit_smul z c hc hinj hfin

end CodexAIGC.Stacks.RelativeDimensionGeneratorLift431

#print axioms CodexAIGC.Stacks.RelativeDimensionGeneratorLift431.variableRescaleAlgEquiv
#print axioms CodexAIGC.Stacks.RelativeDimensionGeneratorLift431.variableRescaleAlgEquiv_toAlgHom
#print axioms CodexAIGC.Stacks.RelativeDimensionGeneratorLift431.aeval_unit_smul_eq_comp
#print axioms CodexAIGC.Stacks.RelativeDimensionGeneratorLift431.finite_injective_aeval_unit_smul
#print axioms CodexAIGC.Stacks.RelativeDimensionGeneratorLift431.exists_finite_injective_fiber_generator_lift
