import CodexAIGCGradedQuotient
import CodexAIGCFiltration

/-! Transport of the actual filtered subspace quotient along a linear
equivalence, with compatibility of the actual quotient projections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace QuotientTransport
variable {L V U : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup U] [Module L U]

def comapGradedEquiv (P Q : Submodule L U) (e : V ≃ₗ[L] U) :
    GradedQuotient (P.comap e.toLinearMap) (Q.comap e.toLinearMap) ≃ₗ[L]
      GradedQuotient P Q := by
  let en := e.ofSubmodule' P
  apply Submodule.Quotient.equiv _ _ en
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    refine ⟨en.symm x, ?_, en.apply_symm_apply x⟩
    change e (en.symm x).val ∈ Q
    have he := congrArg Subtype.val (en.apply_symm_apply x)
    change e (en.symm x).val=x.val at he
    rw [he]
    exact hx

@[simp] theorem comapGradedEquiv_class (P Q : Submodule L U) (e : V ≃ₗ[L] U)
    (x : P.comap e.toLinearMap) :
    comapGradedEquiv P Q e (gradedClass _ _ x)=gradedClass P Q (e.ofSubmodule' P x) := rfl

def subquotientFiltration (P Q : Submodule L U) (F : DecreasingFiltration L U) :
    DecreasingFiltration L (GradedQuotient P Q) :=
  (F.restrict P).quotient (relativeSubspace P Q)

theorem comapGradedEquiv_filtration (P Q : Submodule L U) (e : V ≃ₗ[L] U)
    (F : DecreasingFiltration L U) (p : ℤ) :
    ((subquotientFiltration (P.comap e.toLinearMap) (Q.comap e.toLinearMap)
      (F.comap e.toLinearMap e.injective)).step p).map
        (comapGradedEquiv P Q e).toLinearMap = (subquotientFiltration P Q F).step p := by
  let en := e.ofSubmodule' P
  apply le_antisymm
  · rintro y ⟨x,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨en z,hz,rfl⟩
  · rintro y ⟨z,hz,rfl⟩
    change z.val ∈ F.step p at hz
    refine ⟨gradedClass _ _ (en.symm z),⟨en.symm z,?_,rfl⟩,?_⟩
    · change (en (en.symm z)).val ∈ F.step p
      simpa using hz
    · change comapGradedEquiv P Q e (gradedClass _ _ (en.symm z))=gradedClass P Q z
      rw [comapGradedEquiv_class]
      change gradedClass P Q (en (en.symm z))=gradedClass P Q z
      rw [LinearEquiv.apply_symm_apply]

end QuotientTransport
end CodexAIGC.MixedHodge
