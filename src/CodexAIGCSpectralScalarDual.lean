import CodexAIGCSpectralStrictTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open Complexification
variable (C : FilteredRationalCochainComplex.{u})

theorem complexifiedPageEquiv_ambientProjection (r : ℕ) (a n : ℤ)
    (v : C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n) :
    (C.pageAmbientProjection r a n).baseChange ℂ
      (C.complexifiedPageEquiv r a n (gradedClass _ _ v))=
    (C.spectralBoundaries r a n).mkQ.baseChange ℂ v.val := by
  rw [C.complexifiedPageEquiv_projection]
  have hn := congrArg (fun f => f (C.complexifiedCycleEquiv r a n v))
    (C.pageAmbientProjection_naturality r a n)
  have he := congrArg (fun f => f v) (C.complexifiedCycleEquiv_embedding r a n)
  change ((C.spectralCycles r a n).subtype.baseChange ℂ)
    (C.complexifiedCycleEquiv r a n v)=v.val at he
  change (C.pageAmbientProjection r a n).baseChange ℂ
    (complexGradedProjection _ _ (C.complexifiedCycleEquiv r a n v))=
      (C.spectralBoundaries r a n).mkQ.baseChange ℂ
        (((C.spectralCycles r a n).subtype.baseChange ℂ) (C.complexifiedCycleEquiv r a n v)) at hn
  exact hn.trans (congrArg ((C.spectralBoundaries r a n).mkQ.baseChange ℂ) he)

theorem complexifiedPageEquiv_dualFiltration (r : ℕ) (a n p : ℤ) :
    ((C.toComplexBifiltered.pageDualFiltration r a n).step p).map
      (C.complexifiedPageEquiv r a n).toLinearMap=C.pageDualHodgeStep r a n p := by
  have hc : ∀ v : C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n,
      gradedClass _ _ v ∈ (C.toComplexBifiltered.pageDualFiltration r a n).step p ↔
        C.complexifiedPageEquiv r a n (gradedClass _ _ v) ∈ C.pageDualHodgeStep r a n p := by
    intro v
    let vc : Carrier (C.complex.X n) := v.val
    constructor
    · rintro ⟨z,hz,hzv⟩
      let zc : Carrier (C.complex.X n) := z
      change (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n).mkQ z=
        (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n).mkQ v.val at hzv
      have hb : (vc-zc) ∈ (C.spectralBoundaries r a n).baseChange ℂ := by
        rw [← C.complexified_spectralBoundaries]
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n).mkQ ((vc-zc))=0
        rw [map_sub,hzv,sub_self]
      have hz0 : (C.spectralBoundaries r a n).mkQ.baseChange ℂ ((vc-zc))=0 :=
        by
          change (vc-zc) ∈
            LinearMap.ker ((C.spectralBoundaries r a n).mkQ.baseChange ℂ)
          rw [rational_quotient_projection_kernel (C.spectralBoundaries r a n)]
          exact hb
      have he : (C.spectralBoundaries r a n).mkQ.baseChange ℂ z=
          (C.spectralBoundaries r a n).mkQ.baseChange ℂ v.val := by
        rw [map_sub] at hz0
        exact (sub_eq_zero.mp hz0).symm
      refine ⟨z,hz,?_⟩
      exact he.trans (C.complexifiedPageEquiv_ambientProjection r a n v).symm
    · rintro ⟨z,hz,hzv⟩
      let zc : Carrier (C.complex.X n) := z
      change (C.spectralBoundaries r a n).mkQ.baseChange ℂ z=
        (C.pageAmbientProjection r a n).baseChange ℂ (C.complexifiedPageEquiv r a n (gradedClass _ _ v)) at hzv
      rw [C.complexifiedPageEquiv_ambientProjection] at hzv
      have hz0 : (C.spectralBoundaries r a n).mkQ.baseChange ℂ ((vc-zc))=0 := by
        rw [map_sub,hzv,sub_self]
      have hb : (vc-zc) ∈ C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n := by
        rw [C.complexified_spectralBoundaries]
        change (vc-zc) ∈
          LinearMap.range ((C.spectralBoundaries r a n).subtype.baseChange ℂ)
        rw [← rational_quotient_projection_kernel (C.spectralBoundaries r a n)]
        exact hz0
      have he : (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n).mkQ z=
          (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n).mkQ v.val := by
        have hz0 : (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n).mkQ ((vc-zc))=0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hb
        rw [map_sub] at hz0
        exact (sub_eq_zero.mp hz0).symm
      exact ⟨z,hz,he⟩
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨v,rfl⟩ := (relativeSubspace
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n)
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n)).mkQ_surjective x
    exact (hc v).mp hx
  · intro y hy
    let x := (C.complexifiedPageEquiv r a n).symm y
    have he : C.complexifiedPageEquiv r a n x=y := (C.complexifiedPageEquiv r a n).apply_symm_apply y
    refine ⟨x,?_,he⟩
    obtain ⟨v,hv⟩ := (relativeSubspace
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n)
      (C.toComplexBifiltered.toWeightedCochainComplex.spectralBoundaries r a n)).mkQ_surjective x
    rw [← hv]
    apply (hc v).mpr
    change gradedClass _ _ v=x at hv
    have hm : C.complexifiedPageEquiv r a n (gradedClass _ _ v)=y :=
      (congrArg (C.complexifiedPageEquiv r a n) hv).trans he
    exact hm.symm ▸ hy

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
