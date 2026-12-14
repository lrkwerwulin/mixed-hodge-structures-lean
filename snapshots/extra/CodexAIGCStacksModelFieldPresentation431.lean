import CodexAIGCStacksAbsolutelyIrreducibleModel431
import CodexAIGCStacksMonicKernelDescent431
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Localization.FractionRing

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

theorem IsFractionRing.of_intermediateField_adjoin_eq_top {K L B : Type*} [Field K] [Field L]
    [Algebra K L] [CommRing B] [Algebra K B] (φ : B →ₐ[K] L) (hφ : Function.Injective φ)
    (S : Set L) (hS : IntermediateField.adjoin K S = ⊤) (hSr : S ⊆ Set.range φ) :
    letI := φ.toRingHom.toAlgebra
    IsFractionRing B L := by
  let _ := φ.toRingHom.toAlgebra
  have halg : ∀ b : B, algebraMap B L b = φ b := fun _ => rfl
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr hφ
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin K S := by simp [hS]
  obtain ⟨x, hx, y, hy, hxy⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have hle : Algebra.adjoin K S ≤ φ.range := Algebra.adjoin_le fun s hs => hSr hs
  obtain ⟨a, ha⟩ := hle hx
  obtain ⟨b, hb⟩ := hle hy
  have ha' : φ a = x := ha
  have hb' : φ b = y := hb
  exact ⟨a, b, by rw [halg, halg, ha', hb', hxy]⟩


namespace MvPolynomial

theorem isFractionRing_quotient_of_adjoin_eq_top {K : Type u} [Field K] {L : Type v} [Field L]
    [Algebra K L] {ι : Type w} (v : ι → L)
    (hv : IntermediateField.adjoin K (Set.range v) = ⊤) {I : Ideal (MvPolynomial ι K)}
    (φ : (MvPolynomial ι K ⧸ I) →ₐ[K] L) (hφinj : Function.Injective φ)
    (hφ : φ.comp (Ideal.Quotient.mkₐ K I) = (aeval v : MvPolynomial ι K →ₐ[K] L)) :
    letI := φ.toRingHom.toAlgebra
    IsFractionRing (MvPolynomial ι K ⧸ I) L := by
  refine IsFractionRing.of_intermediateField_adjoin_eq_top φ hφinj _ hv ?_
  rintro - ⟨i, rfl⟩
  refine ⟨Ideal.Quotient.mkₐ K I (X i), ?_⟩
  simpa using congrArg (fun ρ : MvPolynomial ι K →ₐ[K] L => ρ (X i)) hφ


theorem irreducible_map_and_isFractionRing_of_ker_eq_span {K : Type u} [Field K] {L : Type v}
    [Field L] [Algebra K L] {Kbar : Type w} [Field Kbar] [Algebra K Kbar] {ι : Type*} (v : ι → L)
    (hadj : IntermediateField.adjoin K (Set.range v) = ⊤) (hL : IsDomain (L ⊗[K] Kbar))
    {q : MvPolynomial ι K} (hq : q ≠ 0)
    (φ : (MvPolynomial ι K ⧸ Ideal.span {q}) →ₐ[K] L)
    (hφ : φ.comp (Ideal.Quotient.mkₐ K (Ideal.span {q})) = (aeval v : MvPolynomial ι K →ₐ[K] L))
    (hker : RingHom.ker (aeval v : MvPolynomial ι K →ₐ[K] L).toRingHom = Ideal.span {q}) :
    letI := φ.toRingHom.toAlgebra
    Irreducible (q.map (algebraMap K Kbar)) ∧
      IsFractionRing (MvPolynomial ι K ⧸ Ideal.span {q}) L := by
  have hinj : Function.Injective φ :=
    injective_of_comp_quotientMk_eq φ.toRingHom (aeval v : MvPolynomial ι K →ₐ[K] L).toRingHom
      (RingHom.ext fun a => congrArg (fun ρ : MvPolynomial ι K →ₐ[K] L => ρ a) hφ) hker.symm
  exact ⟨irreducible_map_of_isDomain_tensor hL hq φ hinj,
    isFractionRing_quotient_of_adjoin_eq_top v hadj φ hinj hφ⟩


end MvPolynomial
end

#print axioms IsFractionRing.of_intermediateField_adjoin_eq_top
#print axioms MvPolynomial.isFractionRing_quotient_of_adjoin_eq_top
#print axioms MvPolynomial.irreducible_map_and_isFractionRing_of_ker_eq_span
