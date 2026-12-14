import CodexAIGCFilteredGradedEquivalence
import CodexAIGCGradedExactness

/-! The verified graded equivalence is the canonical quotient map and
is natural for actual filtration-preserving linear maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {L V U V' U' : Type*} [Field L]
  [AddCommGroup V] [Module L V] [AddCommGroup U] [Module L U]
  [AddCommGroup V'] [Module L V'] [AddCommGroup U'] [Module L U']

theorem filteredGradedEquiv_class (F : DecreasingFiltration L V)
    (G : DecreasingFiltration L U) (e : V ≃ₗ[L] U)
    (he : ∀ p, (F.step p).map e.toLinearMap = G.step p) (p : ℤ) (x : F.step p) :
    filteredGradedEquiv F G e he p (gradedClass _ _ x) =
      gradedClass _ _ ⟨e x,(he p).le ⟨x,x.property,rfl⟩⟩ := by
  unfold filteredGradedEquiv
  rw [LinearEquiv.trans_apply,subspacePairCast_class,QuotientTransport.comapGradedEquiv_class]
  apply congrArg (gradedClass _ _)
  apply Subtype.ext
  rw [LinearEquiv.ofSubmodule'_apply]
  exact congrArg e (subspaceCast_val _ _ _ x)

theorem filteredGradedEquiv_naturality (F : DecreasingFiltration L V)
    (G : DecreasingFiltration L U) (F' : DecreasingFiltration L V')
    (G' : DecreasingFiltration L U') (e : V ≃ₗ[L] U) (e' : V' ≃ₗ[L] U')
    (he : ∀ p, (F.step p).map e.toLinearMap = G.step p)
    (he' : ∀ p, (F'.step p).map e'.toLinearMap = G'.step p)
    (f : V →ₗ[L] V') (g : U →ₗ[L] U') (hf : F.Preserves F' f)
    (hg : G.Preserves G' g) (hn : ∀ x, e' (f x)=g (e x)) (p : ℤ)
    (x : F.Graded p) :
    filteredGradedEquiv F' G' e' he' p (F.gradedLinear F' f hf p x) =
      G.gradedLinear G' g hg p (filteredGradedEquiv F G e he p x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    change filteredGradedEquiv F' G' e' he' p
      (gradedMap _ _ _ _ f _ _ (gradedClass _ _ z)) =
        gradedMap _ _ _ _ g _ _ (filteredGradedEquiv F G e he p (gradedClass _ _ z))
    rw [gradedMap_class,filteredGradedEquiv_class,filteredGradedEquiv_class,gradedMap_class]
    congr 1
    apply Subtype.ext
    exact hn z.val

end CodexAIGC.MixedHodge
