import CodexAIGCFieldAmbientGradedComparison

/-! Prepared, unverified naturality of the genuine field-valued ambient
scalar graded quotient. No finite-dimensionality, Hodge filtration or
purity assumption is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FieldAmbientGraded
variable {K : Type*} [Field K] [Algebra K ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem complexNumeratorMap_naturality (P : Submodule K V) (P' : Submodule K U)
    (f : V →ₗ[K] U) (hP : ∀ x, x ∈ P → f x ∈ P') :
    (P'.subtype.baseChange ℂ).comp ((numeratorMap P P' f hP).baseChange ℂ) =
      (f.baseChange ℂ).comp (P.subtype.baseChange ℂ) := by
  ext
  rfl

theorem complexGradedMap_naturality (P Q : Submodule K V) (P' Q' : Submodule K U)
    (f : V →ₗ[K] U) (hP : ∀ x, x ∈ P → f x ∈ P')
    (hQ : ∀ x, x ∈ Q → f x ∈ Q') :
    ((gradedMap P Q P' Q' f hP hQ).baseChange ℂ).comp
        (complexGradedProjection P Q) =
      (complexGradedProjection P' Q').comp ((numeratorMap P P' f hP).baseChange ℂ) := by
  ext
  rfl

theorem ambientGradedComparison_naturality (P Q : Submodule K V)
    (P' Q' : Submodule K U) (hQP : Q ≤ P) (hQ'P' : Q' ≤ P')
    (f : V →ₗ[K] U) (hP : ∀ x, x ∈ P → f x ∈ P')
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

end CodexAIGC.MixedHodge.FieldAmbientGraded
