import CodexAIGCRationalHodgeComplex

/-! The actual E1-to-graded-cohomology comparison preserves the induced
Hodge filtration. No differential strictness or Hodge-complex purity is used
in this comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})

abbrev gradedFiltered (a : ℤ) := (C.weightGradedHodgeFiltered a).toDoubleFiltered

def eOneHomologyEquiv (a n : ℤ) :
    C.SpectralPage 1 a n ≃ₗ[ℚ] (C.weightGraded a).homology n :=
  (C.eOneComplexHomologyIso a n).toLinearEquiv

theorem eOneHomology_projection (a n : ℤ) :
    (C.eOneHomologyEquiv a n).toLinearMap.comp
      (gradedClass (C.spectralCycles 1 a n) (C.spectralBoundaries 1 a n)) =
    ((C.gradedFiltered a).cohomologyProjection n).comp (C.cyclesOneToGradedCycles a n) := by
  apply LinearMap.ext
  intro x
  rfl

def cyclesOneToWeight (a n : ℤ) : C.spectralCycles 1 a n →ₗ[ℚ] (C.weight n).step a :=
  numeratorMap (C.spectralCycles 1 a n) ((C.weight n).step a) LinearMap.id (fun _ hx => hx.1)

theorem cyclesOneToWeight_subtype (a n : ℤ) :
    ((C.weight n).step a).subtype.comp (C.cyclesOneToWeight a n)=
      (C.spectralCycles 1 a n).subtype := rfl

theorem cyclesOneToGradedCycles_subtype (a n : ℤ) :
    ((C.gradedFiltered a).cochainCycles n).subtype.comp (C.cyclesOneToGradedCycles a n)=
      (gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))).comp
        (C.cyclesOneToWeight a n) := rfl

def gradedToOneAmbient (a n : ℤ) :
    (C.weight n).Graded a →ₗ[ℚ] C.complex.X n ⧸ C.spectralBoundaries 1 a n :=
  (relativeSubspace ((C.weight n).step a) ((C.weight n).step (a-1))).liftQ
    ((C.spectralBoundaries 1 a n).mkQ.comp ((C.weight n).step a).subtype)
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left hx))

theorem gradedToOneAmbient_projection (a n : ℤ) :
    (C.gradedToOneAmbient a n).comp
      (gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))) =
    (C.spectralBoundaries 1 a n).mkQ.comp ((C.weight n).step a).subtype :=
  Submodule.liftQ_mkQ _ _ _

def gradedCyclesCohomologyToOneAmbient (a n : ℤ) :
    (C.gradedFiltered a).CochainCohomology n →ₗ[ℚ]
      C.complex.X n ⧸ C.spectralBoundaries 1 a n :=
  (LinearMap.range ((C.gradedFiltered a).cochainIncoming n)).liftQ
    ((C.gradedToOneAmbient a n).comp ((C.gradedFiltered a).cochainCycles n).subtype)
    (by
      rintro x ⟨y,rfl⟩
      obtain ⟨v,rfl⟩ := ((C.weight (n-1)).gradedDenominator a).mkQ_surjective y
      change (C.spectralBoundaries 1 a n).mkQ ((C.complex.d (n-1) n).hom v.val)=0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply Submodule.mem_sup_right
      refine ⟨v.val,?_,rfl⟩
      change v.val ∈ (C.weight (n-1)).step (a+(1:ℤ)-1)
      rw [add_sub_cancel_right]
      exact v.property)

def gradedHomologyToOneAmbient (a n : ℤ) :
    (C.weightGraded a).homology n →ₗ[ℚ] C.complex.X n ⧸ C.spectralBoundaries 1 a n :=
  (C.gradedCyclesCohomologyToOneAmbient a n).comp
    ((C.gradedFiltered a).cochainCohomologyIso n).toLinearEquiv.symm.toLinearMap

theorem gradedHomologyToOneAmbient_projection (a n : ℤ) :
    (C.gradedHomologyToOneAmbient a n).comp ((C.gradedFiltered a).cohomologyProjection n)=
      (C.gradedToOneAmbient a n).comp ((C.gradedFiltered a).cochainCycles n).subtype := by
  apply LinearMap.ext
  intro x
  change C.gradedCyclesCohomologyToOneAmbient a n
    (((C.gradedFiltered a).cochainCohomologyIso n).toLinearEquiv.symm
      (((C.gradedFiltered a).cochainCohomologyIso n).toLinearEquiv
        ((LinearMap.range ((C.gradedFiltered a).cochainIncoming n)).mkQ x)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem gradedHomologyToOneAmbient_eOne (a n : ℤ) :
    (C.gradedHomologyToOneAmbient a n).comp (C.eOneHomologyEquiv a n).toLinearMap=
      C.pageAmbientProjection 1 a n := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles 1 a n)
    (C.spectralBoundaries 1 a n)).mkQ_surjective x
  have he := congrArg (fun l => l v) (C.eOneHomology_projection a n)
  change C.eOneHomologyEquiv a n (gradedClass _ _ v)=
    (C.gradedFiltered a).cohomologyProjection n (C.cyclesOneToGradedCycles a n v) at he
  change C.gradedHomologyToOneAmbient a n
    (C.eOneHomologyEquiv a n (gradedClass _ _ v))=_
  rw [he]
  have hg := congrArg (fun l => l (C.cyclesOneToGradedCycles a n v))
    (C.gradedHomologyToOneAmbient_projection a n)
  exact hg

def eOneCohomologyHodge (a n : ℤ) :
    DecreasingFiltration ℂ (Carrier (C.SpectralPage 1 a n)) :=
  ((C.gradedFiltered a).cohomologyHodge n).comap
    ((C.eOneHomologyEquiv a n).baseChange ℚ ℂ _ _).toLinearMap
    ((C.eOneHomologyEquiv a n).baseChange ℚ ℂ _ _).injective

theorem pageDirectHodge_one_le_cohomology (a n p : ℤ) :
    (C.pageDirectHodge 1 a n).step p ≤ (C.eOneCohomologyHodge a n).step p := by
  rintro x ⟨v,hv,rfl⟩
  refine ⟨(C.cyclesOneToGradedCycles a n).baseChange ℂ v,?_,?_⟩
  · change ((C.gradedCycles a n).subtype.baseChange ℂ)
      ((C.cyclesOneToGradedCycles a n).baseChange ℂ v) ∈ (C.gradedHodge a n).step p
    have hn := congrArg (fun l => l.baseChange ℂ) (C.cyclesOneToGradedCycles_subtype a n)
    change (((C.gradedCycles a n).subtype.comp (C.cyclesOneToGradedCycles a n)).baseChange ℂ)=
      (((gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))).comp
        (C.cyclesOneToWeight a n)).baseChange ℂ) at hn
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    rw [← LinearMap.comp_apply,hn]
    change ((gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))).baseChange ℂ)
      ((C.cyclesOneToWeight a n).baseChange ℂ v) ∈
      (((C.hodge n).step p).comap (((C.weight n).step a).subtype.baseChange ℂ)).map
        (complexGradedProjection ((C.weight n).step a) ((C.weight n).step (a-1)))
    refine ⟨(C.cyclesOneToWeight a n).baseChange ℂ v,?_,?_⟩
    · change (((C.weight n).step a).subtype.baseChange ℂ)
        ((C.cyclesOneToWeight a n).baseChange ℂ v) ∈ (C.hodge n).step p
      have hn := congrArg (fun l => l.baseChange ℂ) (C.cyclesOneToWeight_subtype a n)
      rw [LinearMap.baseChange_comp] at hn
      rwa [← LinearMap.comp_apply,hn]
    · rw [complexGradedProjection_eq_baseChange]
  · have hn := congrArg (fun l => l.baseChange ℂ) (C.eOneHomology_projection a n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    rw [complexGradedProjection_eq_baseChange]
    exact (congrArg (fun l => l v) hn).symm

theorem eOneCohomologyHodge_le_dual (a n p : ℤ) :
    (C.eOneCohomologyHodge a n).step p ≤ C.pageDualHodgeStep 1 a n p := by
  intro x hx
  obtain ⟨z,hz,hzx⟩ := hx
  obtain ⟨v,hv,hvz⟩ := hz
  refine ⟨(((C.weight n).step a).subtype.baseChange ℂ) v,hv,?_⟩
  have hg := congrArg (fun l => l.baseChange ℂ) (C.gradedToOneAmbient_projection a n)
  have hc := congrArg (fun l => l.baseChange ℂ) (C.gradedHomologyToOneAmbient_projection a n)
  have he := congrArg (fun l => l.baseChange ℂ) (C.gradedHomologyToOneAmbient_eOne a n)
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hg hc
  rw [LinearMap.baseChange_comp] at he
  change ((C.spectralBoundaries 1 a n).mkQ.baseChange ℂ)
    ((((C.weight n).step a).subtype.baseChange ℂ) v)=
      ((C.pageAmbientProjection 1 a n).baseChange ℂ) x
  calc
    _ = ((C.gradedToOneAmbient a n).baseChange ℂ)
        (complexGradedProjection ((C.weight n).step a) ((C.weight n).step (a-1)) v) := by
      rw [complexGradedProjection_eq_baseChange]
      exact (congrArg (fun l => l v) hg).symm
    _ = ((C.gradedToOneAmbient a n).baseChange ℂ)
        ((((C.gradedFiltered a).cochainCycles n).subtype.baseChange ℂ) z) := congrArg _ hvz
    _ = ((C.gradedHomologyToOneAmbient a n).baseChange ℂ)
        (((C.gradedFiltered a).cohomologyProjection n).baseChange ℂ z) :=
      (congrArg (fun l => l z) hc).symm
    _ = ((C.gradedHomologyToOneAmbient a n).baseChange ℂ)
        ((C.eOneHomologyEquiv a n).toLinearMap.baseChange ℂ x) := congrArg _ hzx
    _ = ((C.pageAmbientProjection 1 a n).baseChange ℂ) x := congrArg (fun l => l x) he

theorem eOneHodgeComparison (a n p : ℤ) :
    (C.pageDirectHodge 1 a n).step p=(C.eOneCohomologyHodge a n).step p := by
  apply le_antisymm (C.pageDirectHodge_one_le_cohomology a n p)
  rw [C.pageDirectHodge_one_eq_dual a n p]
  exact C.eOneCohomologyHodge_le_dual a n p

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
