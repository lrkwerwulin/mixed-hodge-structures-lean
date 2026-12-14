import CodexAIGCSpectralScalarNaturality
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

theorem generalAmbientGradedComparison_natural
    (P Q : Submodule ℚ V) (P' Q' : Submodule ℚ U) (f : V →ₗ[ℚ] U)
    (hP : ∀ x, x ∈ P → f x ∈ P') (hQ : ∀ x, x ∈ Q → f x ∈ Q')
    (hPC : ∀ x, x ∈ P.baseChange ℂ → f.baseChange ℂ x ∈ P'.baseChange ℂ)
    (hQC : ∀ x, x ∈ Q.baseChange ℂ → f.baseChange ℂ x ∈ Q'.baseChange ℂ) :
    (generalAmbientGradedComparison P' Q').toLinearMap.comp
      (gradedMap (P.baseChange ℂ) (Q.baseChange ℂ) (P'.baseChange ℂ) (Q'.baseChange ℂ)
        (f.baseChange ℂ) hPC hQC)=
      ((gradedMap P Q P' Q' f hP hQ).baseChange ℂ).comp
        (generalAmbientGradedComparison P Q).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ)).mkQ_surjective x
  obtain ⟨z,rfl⟩ := (Submodule.toBaseChange.toLinearEquiv ℂ P).surjective v
  have he : (⟨f.baseChange ℂ ((P.subtype.baseChange ℂ) z),hPC _ (Submodule.toBaseChange.toLinearEquiv ℂ P z).property⟩ : P'.baseChange ℂ)=
      Submodule.toBaseChange.toLinearEquiv ℂ P' ((numeratorMap P P' f hP).baseChange ℂ z) := by
    apply Subtype.ext
    exact (congrArg (fun l => l z) (complexNumeratorMap_naturality P P' f hP)).symm
  change generalAmbientGradedComparison P' Q'
    (gradedClass (P'.baseChange ℂ) (Q'.baseChange ℂ) ⟨_,_⟩)=
      (gradedMap P Q P' Q' f hP hQ).baseChange ℂ
        (generalAmbientGradedComparison P Q
          (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ) (Submodule.toBaseChange.toLinearEquiv ℂ P z)))
  rw [generalAmbientGradedComparison_class]
  have hn := (congrArg (fun l => l z) (complexGradedMap_naturality P Q P' Q' f hP hQ)).symm
  change complexGradedProjection P' Q' ((numeratorMap P P' f hP).baseChange ℂ z)=
    (gradedMap P Q P' Q' f hP hQ).baseChange ℂ (complexGradedProjection P Q z) at hn
  exact (congrArg (fun v : P'.baseChange ℂ => generalAmbientGradedComparison P' Q'
    (gradedClass _ _ v)) he).trans
      ((generalAmbientGradedComparison_class P' Q' _).trans hn)

end CodexAIGC.MixedHodge.Complexification
