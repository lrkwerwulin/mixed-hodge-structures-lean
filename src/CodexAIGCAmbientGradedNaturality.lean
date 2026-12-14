import CodexAIGCAmbientGradedComparison
import CodexAIGCMixedGradedMorphisms
import CodexAIGCBifilteredWeightSplitting

/-! Naturality and exact Hodge-step transport for the actual ambient scalar
weight quotient. Neither finite dimensionality nor differential strictness is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]

theorem ambientGradedComparison_naturality (P Q : Submodule ℚ V)
    (P' Q' : Submodule ℚ U) (hQP : Q ≤ P) (hQ'P' : Q' ≤ P')
    (f : V →ₗ[ℚ] U) (hP : ∀ x, x ∈ P → f x ∈ P')
    (hQ : ∀ x, x ∈ Q → f x ∈ Q')
    (hPC : ∀ x, x ∈ P.baseChange ℂ → f.baseChange ℂ x ∈ P'.baseChange ℂ)
    (hQC : ∀ x, x ∈ Q.baseChange ℂ → f.baseChange ℂ x ∈ Q'.baseChange ℂ) :
    ((gradedMap P Q P' Q' f hP hQ).baseChange ℂ).comp
        (ambientGradedComparison P Q hQP).toLinearMap =
      (ambientGradedComparison P' Q' hQ'P').toLinearMap.comp
        (gradedMap (P.baseChange ℂ) (Q.baseChange ℂ)
          (P'.baseChange ℂ) (Q'.baseChange ℂ) (f.baseChange ℂ) hPC hQC) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (Submodule.mkQ_surjective (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ))) x
  obtain ⟨t,rfl⟩ := (Submodule.toBaseChange.toLinearEquiv ℂ P).surjective v
  change ((gradedMap P Q P' Q' f hP hQ).baseChange ℂ)
      (ambientGradedComparison P Q hQP
        (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
          (Submodule.toBaseChange.toLinearEquiv ℂ P t))) =
    ambientGradedComparison P' Q' hQ'P'
      (gradedMap (P.baseChange ℂ) (Q.baseChange ℂ)
        (P'.baseChange ℂ) (Q'.baseChange ℂ) (f.baseChange ℂ) hPC hQC
          (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
            (Submodule.toBaseChange.toLinearEquiv ℂ P t)))
  rw [ambientGradedComparison_class, gradedMap_class]
  have hn : numeratorMap (P.baseChange ℂ) (P'.baseChange ℂ) (f.baseChange ℂ) hPC
      (Submodule.toBaseChange.toLinearEquiv ℂ P t) =
        Submodule.toBaseChange.toLinearEquiv ℂ P'
          ((numeratorMap P P' f hP).baseChange ℂ t) := by
    apply Subtype.ext
    exact (LinearMap.congr_fun (complexNumeratorMap_naturality P P' f hP) t).symm
  rw [hn, ambientGradedComparison_class]
  exact LinearMap.congr_fun (complexGradedMap_naturality P Q P' Q' f hP hQ) t

theorem ambientGradedComparison_hodge (W : IncreasingFiltration ℚ V)
    (F : DecreasingFiltration ℂ (Carrier V)) (m p : ℤ) :
    ((BifilteredWeightSplitting.gradedHodge W.complexify F m).step p).map
        (ambientGradedComparison (W.step m) (W.step (m-1))
          (W.predecessor_le m)).toLinearMap =
      (inducedGradedHodge W F m).step p := by
  change (((F.step p).comap ((W.step m).baseChange ℂ).subtype).map
    (gradedClass ((W.step m).baseChange ℂ) ((W.step (m-1)).baseChange ℂ))).map _ =
      ((F.step p).comap ((W.step m).subtype.baseChange ℂ)).map
        (complexGradedProjection (W.step m) (W.step (m-1)))
  apply le_antisymm
  · rintro x ⟨y,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨t,rfl⟩ := (Submodule.toBaseChange.toLinearEquiv ℂ (W.step m)).surjective v
    exact ⟨t,hv,(ambientGradedComparison_class _ _ _ t).symm⟩
  · rintro x ⟨t,ht,rfl⟩
    exact ⟨gradedClass _ _ (Submodule.toBaseChange.toLinearEquiv ℂ (W.step m) t),
      ⟨Submodule.toBaseChange.toLinearEquiv ℂ (W.step m) t,ht,rfl⟩,
      ambientGradedComparison_class _ _ _ t⟩

end CodexAIGC.MixedHodge
