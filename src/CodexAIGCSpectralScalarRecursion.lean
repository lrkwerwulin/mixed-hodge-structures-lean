import CodexAIGCSpectralPageDifferentials
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open Complexification
variable (C : FilteredRationalCochainComplex.{u})

theorem complexifiedPageCycles_image (r : ℕ) (a n : ℤ) :
    (C.toComplexBifiltered.toWeightedCochainComplex.pageCycles r a n).map
      (C.complexifiedPageEquiv r a n).toLinearMap=
      (C.pageCycles r a n).baseChange ℂ := by
  change _=LinearMap.range ((C.pageCycles r a n).subtype.baseChange ℂ)
  rw [rational_kernel_embedding_range]
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    have h := congrArg (fun f => f x) (C.complexifiedPageEquiv_differential r a n)
    change C.complexifiedPageEquiv r (a-(r:ℤ)) (n+1)
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n x)=
      (C.spectralDifferential r a n).baseChange ℂ (C.complexifiedPageEquiv r a n x) at h
    rw [hx,map_zero] at h
    exact h.symm
  · intro y hy
    let x := (C.complexifiedPageEquiv r a n).symm y
    refine ⟨x,?_,by exact (C.complexifiedPageEquiv r a n).apply_symm_apply y⟩
    apply (C.complexifiedPageEquiv r (a-(r:ℤ)) (n+1)).injective
    rw [map_zero]
    have h := congrArg (fun f => f x) (C.complexifiedPageEquiv_differential r a n)
    change C.complexifiedPageEquiv r (a-(r:ℤ)) (n+1)
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n x)=
      (C.spectralDifferential r a n).baseChange ℂ (C.complexifiedPageEquiv r a n x) at h
    rw [LinearEquiv.apply_symm_apply,hy] at h
    exact h

def complexifiedPageCyclesEquiv (r : ℕ) (a n : ℤ) :
    C.toComplexBifiltered.toWeightedCochainComplex.pageCycles r a n ≃ₗ[ℂ]
      Carrier (C.pageCycles r a n) :=
  ((C.complexifiedPageEquiv r a n).ofSubmodules _ _ (C.complexifiedPageCycles_image r a n)).trans
    (Submodule.toBaseChange.toLinearEquiv ℂ (C.pageCycles r a n)).symm

 theorem complexifiedPageCyclesEquiv_embedding (r : ℕ) (a n : ℤ) :
    ((C.pageCycles r a n).subtype.baseChange ℂ).comp
      (C.complexifiedPageCyclesEquiv r a n).toLinearMap=
    (C.complexifiedPageEquiv r a n).toLinearMap.comp
      (C.toComplexBifiltered.toWeightedCochainComplex.pageCycles r a n).subtype := by
  ext x
  change ((Submodule.toBaseChange.toLinearEquiv ℂ (C.pageCycles r a n))
    ((Submodule.toBaseChange.toLinearEquiv ℂ (C.pageCycles r a n)).symm
      ((C.complexifiedPageEquiv r a n).ofSubmodules _ _ (C.complexifiedPageCycles_image r a n) x))).val=_
  rw [LinearEquiv.apply_symm_apply]
  rfl

 theorem complexifiedCycleEquiv_succ_inclusion (r : ℕ) (a n : ℤ)
    (v : C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles (r+1) a n) :
    C.complexifiedCycleEquiv r a n
      ⟨v.val,C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles_succ_le r a n v.property⟩=
    (numeratorMap (C.spectralCycles (r+1) a n) (C.spectralCycles r a n)
      LinearMap.id (fun _ hx => C.spectralCycles_succ_le r a n hx)).baseChange ℂ
      (C.complexifiedCycleEquiv (r+1) a n v) := by
  apply tensorSubspaceEmbedding_injective (C.spectralCycles r a n)
  have hl := congrArg (fun f => f
    (⟨v.val,C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles_succ_le r a n v.property⟩ :
      C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n))
    (C.complexifiedCycleEquiv_embedding r a n)
  have hr := congrArg (fun f => f v) (C.complexifiedCycleEquiv_embedding (r+1) a n)
  have hn := congrArg (fun f => f (C.complexifiedCycleEquiv (r+1) a n v))
    (complexNumeratorMap_naturality (C.spectralCycles (r+1) a n) (C.spectralCycles r a n)
      LinearMap.id (fun _ hx => C.spectralCycles_succ_le r a n hx))
  change ((C.spectralCycles r a n).subtype.baseChange ℂ)
    ((numeratorMap (C.spectralCycles (r+1) a n) (C.spectralCycles r a n)
      LinearMap.id (fun _ hx => C.spectralCycles_succ_le r a n hx)).baseChange ℂ
        (C.complexifiedCycleEquiv (r+1) a n v))=
      LinearMap.id.baseChange ℂ (((C.spectralCycles (r+1) a n).subtype.baseChange ℂ)
        (C.complexifiedCycleEquiv (r+1) a n v)) at hn
  rw [LinearMap.baseChange_id,LinearMap.id_apply] at hn
  exact hl.trans (hn.trans hr).symm

 theorem complexifiedPageCyclesEquiv_nextCycles (r : ℕ) (a n : ℤ) :
    (C.complexifiedPageCyclesEquiv r a n).toLinearMap.comp
      (C.toComplexBifiltered.toWeightedCochainComplex.nextCyclesToPageCycles r a n)=
      ((C.nextCyclesToPageCycles r a n).baseChange ℂ).comp
        (C.complexifiedCycleEquiv (r+1) a n).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply tensorSubspaceEmbedding_injective (C.pageCycles r a n)
  have he := congrArg (fun f => f
    (C.toComplexBifiltered.toWeightedCochainComplex.nextCyclesToPageCycles r a n v))
      (C.complexifiedPageCyclesEquiv_embedding r a n)
  change ((C.pageCycles r a n).subtype.baseChange ℂ)
    (C.complexifiedPageCyclesEquiv r a n
      (C.toComplexBifiltered.toWeightedCochainComplex.nextCyclesToPageCycles r a n v))=
    C.complexifiedPageEquiv r a n (gradedClass _ _
      ⟨v.val,C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles_succ_le r a n v.property⟩) at he
  rw [C.complexifiedPageEquiv_projection,C.complexifiedCycleEquiv_succ_inclusion] at he
  have hn : ((C.pageCycles r a n).subtype.baseChange ℂ).comp
      ((C.nextCyclesToPageCycles r a n).baseChange ℂ)=
    (complexGradedProjection (C.spectralCycles r a n) (C.spectralBoundaries r a n)).comp
      ((numeratorMap (C.spectralCycles (r+1) a n) (C.spectralCycles r a n)
        LinearMap.id (fun _ hx => C.spectralCycles_succ_le r a n hx)).baseChange ℂ) := by
    ext
    rfl
  exact he.trans (congrArg (fun f => f (C.complexifiedCycleEquiv (r+1) a n v)) hn).symm

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
