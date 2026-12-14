import CodexAIGCGeneralMixedEOnePureDifferential
import CodexAIGCCoefficientHodgeStrictness

/-! Prepared, unverified E1 strictness on the actual native complex page.
It follows from the genuine coefficient Hodge morphism, the canonical
scalar differential square, and the proved native F comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem eOneDifferential_native_strict (a n p : ℤ) :
    ((H.native.bifiltered.pageDirectFiltration 1 a n).step p).map
      (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n) =
    (H.native.bifiltered.pageDirectFiltration 1 (a-1) (n+1)).step p ⊓
      LinearMap.range
        (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n) := by
  letI := H.eOne_field_finite a n
  letI := H.eOne_field_finite (a-1) (n+1)
  let d := H.rationalized.weighted.spectralDifferential 1 a n
  let dC := H.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n
  let e := H.eOneScalarEquiv a n
  let e' := H.eOneScalarEquiv (a-1) (n+1)
  have hF : ((H.eOneHodge a n).hodge.step p).map e.toLinearMap =
      (H.native.bifiltered.pageDirectFiltration 1 a n).step p := by
    rw [H.eOneHodge_scalar_hodge_step a n p]
    exact (H.native.bifiltered.eOneDirectFiltration_eq_cohomologyComap a n p).symm
  have hF' : ((H.eOneHodge (a-1) (n+1)).hodge.step p).map e'.toLinearMap =
      (H.native.bifiltered.pageDirectFiltration 1 (a-1) (n+1)).step p := by
    rw [H.eOneHodge_scalar_hodge_step (a-1) (n+1) p]
    exact (H.native.bifiltered.eOneDirectFiltration_eq_cohomologyComap (a-1) (n+1) p).symm
  have hd : e'.toLinearMap.comp (d.baseChange ℂ) = dC.comp e.toLinearMap :=
    H.eOneScalarEquiv_differential a n
  have hs := (H.eOneDifferentialHodgeMorphism a n).strict_hodge_step p
  change ((H.eOneHodge a n).hodge.step p).map (d.baseChange ℂ) =
    (H.eOneHodge (a-1) (n+1)).hodge.step p ⊓ LinearMap.range (d.baseChange ℂ) at hs
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨H.native.bifiltered.spectralDifferential_direct_filtration_preserves
      1 a n p ⟨x,hx,rfl⟩,⟨x,rfl⟩⟩
  · rintro y ⟨hy,x,hxy⟩
    have hyF : e'.symm y ∈ (H.eOneHodge (a-1) (n+1)).hodge.step p := by
      rw [← hF'] at hy
      obtain ⟨z,hz,hzy⟩ := hy
      have hzEq : z = e'.symm y := e'.injective (hzy.trans (e'.apply_symm_apply y).symm)
      rw [hzEq] at hz
      exact hz
    have hyRange : e'.symm y ∈ LinearMap.range (d.baseChange ℂ) := by
      refine ⟨e.symm x,?_⟩
      apply e'.injective
      have hh := LinearMap.congr_fun hd (e.symm x)
      change e' ((d.baseChange ℂ) (e.symm x)) = dC (e (e.symm x)) at hh
      rw [LinearEquiv.apply_symm_apply] at hh
      have hxyD : dC x = y := hxy
      have hhD := hh.trans hxyD
      change e' ((d.baseChange ℂ) (e.symm x)) = e' (e'.symm y)
      rw [LinearEquiv.apply_symm_apply]
      exact hhD
    have hyMap : e'.symm y ∈ ((H.eOneHodge a n).hodge.step p).map (d.baseChange ℂ) := by
      rw [hs]
      exact ⟨hyF,hyRange⟩
    obtain ⟨z,hz,hdz⟩ := hyMap
    refine ⟨e z,?_,?_⟩
    · rw [← hF]
      exact ⟨z,hz,rfl⟩
    · have hh := LinearMap.congr_fun hd z
      exact hh.symm.trans ((congrArg e' hdz).trans (e'.apply_symm_apply y))

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex