import CodexAIGCSpectralScalarNaturality
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open Complexification
variable (C : FilteredRationalCochainComplex.{u})

 theorem complexifiedPageEquiv_directFiltration (r : ℕ) (a n p : ℤ) :
    ((C.toComplexBifiltered.pageDirectFiltration r a n).step p).map
      (C.complexifiedPageEquiv r a n).toLinearMap=(C.pageDirectHodge r a n).step p := by
  apply le_antisymm
  · rintro y ⟨x,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨C.complexifiedCycleEquiv r a n v,?_,?_⟩
    · change ((C.spectralCycles r a n).subtype.baseChange ℂ)
        (C.complexifiedCycleEquiv r a n v) ∈ (C.hodge n).step p
      have h := congrArg (fun f => f v) (C.complexifiedCycleEquiv_embedding r a n)
      change ((C.spectralCycles r a n).subtype.baseChange ℂ)
        (C.complexifiedCycleEquiv r a n v)=v.val at h
      rw [h]
      exact hv
    · exact (C.complexifiedPageEquiv_projection r a n v).symm
  · rintro y ⟨v,hv,rfl⟩
    let x := (C.complexifiedCycleEquiv r a n).symm v
    have hx : x.val ∈ (C.hodge n).step p := by
      have h := congrArg (fun f => f x) (C.complexifiedCycleEquiv_embedding r a n)
      change ((C.spectralCycles r a n).subtype.baseChange ℂ)
        (C.complexifiedCycleEquiv r a n x)=x.val at h
      rw [LinearEquiv.apply_symm_apply] at h
      exact h ▸ hv
    refine ⟨gradedClass _ _ x,⟨x,hx,rfl⟩,?_⟩
    exact (C.complexifiedPageEquiv_projection r a n x).trans
      (congrArg (complexGradedProjection (C.spectralCycles r a n) (C.spectralBoundaries r a n))
        ((C.complexifiedCycleEquiv r a n).apply_symm_apply v))

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
