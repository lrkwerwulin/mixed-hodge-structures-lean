import CodexAIGCStacksMonicKernelDescent431
import CodexAIGCStacksFractionFieldModelRange431

/-!
SPDX-License-Identifier: Apache-2.0
Unfrozen source-only closed monic-model prerequisite draft from exact c496.
Original selected definitions, statements and proof bodies are retained; packaging changes
are explicit in the draft facts. No model-existence, independent acceptance or native claim.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped nonZeroDivisors
open MvPolynomial
universe u v

namespace MvPolynomial

theorem isDomain_and_isFractionRing_quotient_of_monic {A : Type u} [CommRing A] [IsDomain A]
    {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K] {L : Type v} [Field L]
    [Algebra K L] {n : ℕ} (v : Fin (n + 1) → L)
    (hv : IntermediateField.adjoin K (Set.range v) = ⊤)
    {P : MvPolynomial (Fin (n + 1)) A} (hmonic : (finLastEquiv A n P).Monic)
    (hker : RingHom.ker (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] L).toRingHom =
      Ideal.span {P.map (algebraMap A K)}) :
    IsDomain (MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span {P}) ∧
      ∀ φ : (MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span {P}) →+* L,
        φ.comp (Ideal.Quotient.mk (Ideal.span {P})) =
            (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] L).toRingHom.comp
              (MvPolynomial.map (algebraMap A K)) →
          letI := φ.toAlgebra
          IsFractionRing (MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span {P}) L := by
  -- The kernel of evaluation at `v`, restricted to the polynomial ring over `A`.
  have hkerA : RingHom.ker ((aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] L).toRingHom.comp
      (MvPolynomial.map (algebraMap A K))) = Ideal.span {P} :=
    MvPolynomial.ker_comp_map_eq_span_of_monic (algebraMap A K) (IsFractionRing.injective A K) _
      hmonic hker
  -- Any factorisation of that evaluation through the quotient is injective.
  have hinj : ∀ φ : (MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span {P}) →+* L,
      φ.comp (Ideal.Quotient.mk (Ideal.span {P})) =
          (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] L).toRingHom.comp
            (MvPolynomial.map (algebraMap A K)) →
        Function.Injective φ := fun φ hφ ↦
    MvPolynomial.injective_of_comp_quotientMk_eq φ _ hφ hkerA.symm
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · let φ₀ : (MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span {P}) →+* L :=
      Ideal.Quotient.lift (Ideal.span {P})
        ((aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] L).toRingHom.comp
          (MvPolynomial.map (algebraMap A K)))
        (fun x hx ↦ by rwa [← hkerA, RingHom.mem_ker] at hx)
    exact Function.Injective.isDomain φ₀ (hinj φ₀ (RingHom.ext fun _ ↦ rfl))
  · refine IsFractionRing.of_adjoin_eq_top_of_isFractionRing (A := A) (K := K) φ (hinj φ hφ) v
      hv (fun a ↦ ?_) ?_
    · exact ⟨Ideal.Quotient.mk _ (C a), by simpa using RingHom.congr_fun hφ (C a)⟩
    · rintro - ⟨i, rfl⟩
      exact ⟨Ideal.Quotient.mk _ (X i), by simpa using RingHom.congr_fun hφ (X i)⟩


end MvPolynomial

end

#print axioms MvPolynomial.isDomain_and_isFractionRing_quotient_of_monic
