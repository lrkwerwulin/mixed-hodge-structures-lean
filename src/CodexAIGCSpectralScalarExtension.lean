import CodexAIGCGenericSpectralDual
import CodexAIGCSpectralFiltrations
import CodexAIGCAmbientGradedComparison
import CodexAIGCPureSubquotients
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.Complexification
open scoped TensorProduct
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

theorem baseChange_comap (f : V →ₗ[ℚ] U) (Q : Submodule ℚ U) :
    (Q.comap f).baseChange ℂ=(Q.baseChange ℂ).comap (f.baseChange ℂ) := by
  have he : Q.comap f=LinearMap.ker (Q.mkQ.comp f) := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  rw [he]
  change LinearMap.range ((LinearMap.ker (Q.mkQ.comp f)).subtype.baseChange ℂ)=_
  rw [rational_kernel_embedding_range,LinearMap.baseChange_comp,LinearMap.ker_comp,
    rational_quotient_projection_kernel]
  rfl

theorem baseChange_inf (P Q : Submodule ℚ V) :
    (P ⊓ Q).baseChange ℂ=P.baseChange ℂ ⊓ Q.baseChange ℂ := by
  have he : P ⊓ Q=(Q.comap P.subtype).map P.subtype := by
    rw [Submodule.map_comap_subtype,inf_comm]
  rw [he,baseChange_map,baseChange_comap,Submodule.map_comap_eq]
  rfl

theorem baseChange_sup (P Q : Submodule ℚ V) :
    (P ⊔ Q).baseChange ℂ=P.baseChange ℂ ⊔ Q.baseChange ℂ := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
    change (1 : ℂ) ⊗ₜ[ℚ] (p+q) ∈ P.baseChange ℂ ⊔ Q.baseChange ℂ
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.tmul_mem_baseChange_of_mem 1 hp))
      (Submodule.mem_sup_right (Submodule.tmul_mem_baseChange_of_mem 1 hq))
  · exact sup_le (Submodule.baseChange_mono ℂ le_sup_left)
      (Submodule.baseChange_mono ℂ le_sup_right)

/-- Flatness identifies the relative denominator even when Q is not contained in P. -/
theorem generalExtendedDenominator_toBaseChange (P Q : Submodule ℚ V) :
    (complexExtendedDenominator P Q).map
      (Submodule.toBaseChange.toLinearEquiv ℂ P).toLinearMap=
        relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ) := by
  apply Submodule.map_injective_of_injective (P.baseChange ℂ).injective_subtype
  rw [← Submodule.map_comp]
  change ((relativeSubspace P Q).baseChange ℂ).map (P.subtype.baseChange ℂ)=
    ((Q.baseChange ℂ).comap (P.baseChange ℂ).subtype).map (P.baseChange ℂ).subtype
  rw [← baseChange_map,Submodule.map_comap_subtype,baseChange_inf,Submodule.map_comap_subtype]

/-- Scalar extension of any subspace pair quotient, without B contained in Z. -/
def generalAmbientGradedComparison (P Q : Submodule ℚ V) :
    GradedQuotient (P.baseChange ℂ) (Q.baseChange ℂ) ≃ₗ[ℂ] Carrier (GradedQuotient P Q) :=
  (Submodule.Quotient.equiv (complexExtendedDenominator P Q)
    (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ))
    (Submodule.toBaseChange.toLinearEquiv ℂ P)
    (generalExtendedDenominator_toBaseChange P Q)).symm.trans
      (complexGradedQuotientEquiv P Q).symm

@[simp] theorem generalAmbientGradedComparison_class (P Q : Submodule ℚ V)
    (x : ℂ ⊗[ℚ] P) :
    generalAmbientGradedComparison P Q
      (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
        (Submodule.toBaseChange.toLinearEquiv ℂ P x))=complexGradedProjection P Q x := by
  let e := Submodule.Quotient.equiv (complexExtendedDenominator P Q)
    (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ))
    (Submodule.toBaseChange.toLinearEquiv ℂ P)
    (generalExtendedDenominator_toBaseChange P Q)
  change (complexGradedQuotientEquiv P Q).symm
    (e.symm (e ((complexExtendedDenominator P Q).mkQ x)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

end CodexAIGC.MixedHodge.Complexification
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open Complexification
variable (C : FilteredRationalCochainComplex.{u})

theorem complexified_spectralCycles (r : ℕ) (a n : ℤ) :
    C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n=
      (C.spectralCycles r a n).baseChange ℂ := by
  rw [WeightedCochainComplex.spectralCycles, spectralCycles,baseChange_inf,baseChange_comap]
  rfl

theorem complexified_spectralBoundaries (r : ℕ) (a n : ℤ) :
    C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n=
      (C.spectralBoundaries r a n).baseChange ℂ := by
  rw [WeightedCochainComplex.spectralBoundaries, spectralBoundaries,baseChange_sup,baseChange_map]
  rfl

/-- The actual complex-complex spectral page equals the complexified rational page. -/
def complexifiedPageEquiv (r : ℕ) (a n : ℤ) :
    C.toComplexBifiltered.page r a n ≃ₗ[ℂ] Carrier (C.SpectralPage r a n) :=
  (LinearEquiv.cast (R := ℂ) (M := fun t : Submodule ℂ (Carrier (C.complex.X n)) ×
      Submodule ℂ (Carrier (C.complex.X n)) => GradedQuotient t.1 t.2)
    (show (C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n,
      C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n)=
      ((C.spectralCycles r a n).baseChange ℂ,(C.spectralBoundaries r a n).baseChange ℂ)
      from Prod.ext (C.complexified_spectralCycles r a n) (C.complexified_spectralBoundaries r a n))).trans
    (generalAmbientGradedComparison (C.spectralCycles r a n) (C.spectralBoundaries r a n))

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
