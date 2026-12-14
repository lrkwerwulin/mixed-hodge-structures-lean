import CodexAIGCFilteredQuotientTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GradedSubspaceEquivalence
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
variable (e : V ≃ₗ[K] U) (P Q : Submodule K V) (P' Q' : Submodule K U)
  (hP : P.map e.toLinearMap = P') (hQ : Q.map e.toLinearMap = Q')
include hP in
theorem preserves (x : V) (hx : x ∈ P) : e x ∈ P' := by
  rw [←hP]
  exact ⟨x,hx,rfl⟩
include hP in
theorem symm_preserves (x : U) (hx : x ∈ P') : e.symm x ∈ P := by
  rw [←hP] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  simpa only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using! hy

def equiv : GradedQuotient P Q ≃ₗ[K] GradedQuotient P' Q' := by
  let f := gradedMap P Q P' Q' e.toLinearMap (preserves e P P' hP) (preserves e Q Q' hQ)
  let g := gradedMap P' Q' P Q e.symm.toLinearMap (symm_preserves e P P' hP) (symm_preserves e Q Q' hQ)
  apply LinearEquiv.ofLinear f g
  · apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relativeSubspace P' Q').mkQ_surjective x
    change gradedClass P' Q' ⟨e (e.symm v.val),_⟩ = gradedClass P' Q' v
    apply congrArg (gradedClass P' Q')
    apply Subtype.ext
    exact e.apply_symm_apply v.val
  · apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relativeSubspace P Q).mkQ_surjective x
    change gradedClass P Q ⟨e.symm (e v.val),_⟩ = gradedClass P Q v
    apply congrArg (gradedClass P Q)
    apply Subtype.ext
    exact e.symm_apply_apply v.val

theorem equiv_class (x : P) :
    equiv e P Q P' Q' hP hQ (gradedClass P Q x) =
      gradedClass P' Q' ⟨e x.val,preserves e P P' hP x.val x.property⟩ := rfl

theorem equiv_filtration (F : DecreasingFiltration K V) (G : DecreasingFiltration K U)
    (hF : ∀ p, (F.step p).map e.toLinearMap = G.step p) (p : ℤ) :
    ((QuotientTransport.subquotientFiltration P Q F).step p).map
      (equiv e P Q P' Q' hP hQ).toLinearMap =
    (QuotientTransport.subquotientFiltration P' Q' G).step p := by
  apply le_antisymm
  · rintro z ⟨x,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨⟨e y.val,preserves e P P' hP y.val y.property⟩,
      preserves e (F.step p) (G.step p) (hF p) y.val hy,rfl⟩
  · rintro z ⟨y,hy,rfl⟩
    let x : P := ⟨e.symm y.val,symm_preserves e P P' hP y.val y.property⟩
    refine ⟨gradedClass P Q x,⟨x,symm_preserves e (F.step p) (G.step p) (hF p) y.val hy,rfl⟩,?_⟩
    change equiv e P Q P' Q' hP hQ (gradedClass P Q x) = gradedClass P' Q' y
    rw [equiv_class]
    apply congrArg (gradedClass P' Q')
    apply Subtype.ext
    exact e.apply_symm_apply y.val
end CodexAIGC.MixedHodge.GradedSubspaceEquivalence