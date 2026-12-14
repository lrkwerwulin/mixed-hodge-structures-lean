import CodexAIGCStacksPolynomialQuotientBaseChange431
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Maximal

/-!
SPDX-License-Identifier: Apache-2.0
Unfrozen source-only mathematical draft of the actual monic hypersurface existence producer.
All selected fixed-c496 statements and proof bodies are retained. Primitive7 and the selected
polynomial-quotient tensor V2 remain pending independent parents at the recorded source hashes.
No SourcePlan/Prepared, independent acceptance, native result or full0559 completion is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v w
namespace MvPolynomial

theorem irreducible_map_of_isDomain_tensor {K : Type u} [Field K] {Kbar : Type v} [Field Kbar]
    [Algebra K Kbar] {ι : Type w} {L : Type*} [CommRing L] [Algebra K L]
    (hL : IsDomain (L ⊗[K] Kbar)) {q : MvPolynomial ι K} (hq : q ≠ 0)
    (φ : (MvPolynomial ι K ⧸ Ideal.span {q}) →ₐ[K] L) (hφ : Function.Injective φ) :
    Irreducible (q.map (algebraMap K Kbar)) := by
  have _ := hL
  have hinj : Function.Injective (Algebra.TensorProduct.map φ (AlgHom.id K Kbar)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := Kbar) φ.toLinearMap hφ
  have hdom : IsDomain ((MvPolynomial ι K ⧸ Ideal.span {q}) ⊗[K] Kbar) :=
    hinj.isDomain (Algebra.TensorProduct.map φ (AlgHom.id K Kbar)).toRingHom
  have hdom2 : IsDomain (MvPolynomial ι Kbar ⧸ Ideal.span {q.map (algebraMap K Kbar)}) :=
    MulEquiv.isDomain _
      (MvPolynomial.quotientSpanTensorEquiv K Kbar ι q).symm.toRingEquiv.toMulEquiv
  have hprime : (Ideal.span {q.map (algebraMap K Kbar)}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom2
  have hqne : q.map (algebraMap K Kbar) ≠ 0 := fun h => hq <|
    MvPolynomial.map_injective _ (algebraMap K Kbar).injective (by simpa using h)
  exact ((Ideal.span_singleton_prime hqne).mp hprime).irreducible

/-- `MvPolynomial.irreducible_map_of_isDomain_tensor` with the hypothesis on `L` in the form
Step A supplies it: `L` is geometrically integral over `K`. -/

end MvPolynomial
end

#print axioms MvPolynomial.irreducible_map_of_isDomain_tensor
