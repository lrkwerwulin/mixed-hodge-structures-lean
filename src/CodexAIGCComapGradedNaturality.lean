import CodexAIGCFilteredQuotientTransport

/-! Prepared and unverified: actual quotient transport is natural for
linear-equivalence squares and genuine numerator/denominator maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.QuotientTransport
variable {L V U V' U' : Type*} [Field L]
  [AddCommGroup V] [Module L V] [AddCommGroup U] [Module L U]
  [AddCommGroup V'] [Module L V'] [AddCommGroup U'] [Module L U']

theorem comapGradedEquiv_natural
    (P Q : Submodule L V') (P' Q' : Submodule L U')
    (e : V ≃ₗ[L] V') (d : U ≃ₗ[L] U') (f : V →ₗ[L] U) (g : V' →ₗ[L] U')
    (hcomm : d.toLinearMap.comp f = g.comp e.toLinearMap)
    (hP : ∀ x,x ∈ P → g x ∈ P') (hQ : ∀ x,x ∈ Q → g x ∈ Q')
    (hfP : ∀ x,x ∈ P.comap e.toLinearMap → f x ∈ P'.comap d.toLinearMap)
    (hfQ : ∀ x,x ∈ Q.comap e.toLinearMap → f x ∈ Q'.comap d.toLinearMap) :
    (comapGradedEquiv P' Q' d).toLinearMap.comp
      (gradedMap (P.comap e.toLinearMap) (Q.comap e.toLinearMap)
        (P'.comap d.toLinearMap) (Q'.comap d.toLinearMap) f hfP hfQ) =
    (gradedMap P Q P' Q' g hP hQ).comp (comapGradedEquiv P Q e).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (Submodule.mkQ_surjective
    (relativeSubspace (P.comap e.toLinearMap) (Q.comap e.toLinearMap))) x
  change comapGradedEquiv P' Q' d
    (gradedMap _ _ _ _ f hfP hfQ (gradedClass _ _ v)) =
    gradedMap P Q P' Q' g hP hQ (comapGradedEquiv P Q e (gradedClass _ _ v))
  rw [gradedMap_class,comapGradedEquiv_class,comapGradedEquiv_class,gradedMap_class]
  congr 1
  apply Subtype.ext
  exact LinearMap.congr_fun hcomm v.val

end CodexAIGC.MixedHodge.QuotientTransport
