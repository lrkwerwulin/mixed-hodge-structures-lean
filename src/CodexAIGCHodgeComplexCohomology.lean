import CodexAIGCHodgeDegenerationInduction

/-! Actual homology mixed Hodge structures from the finite-page Deligne
criterion. The criterion remains an explicit intermediate input until its
scalar-extension proof is connected. No total cohomology purity is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open Complexification

theorem isPure_of_equiv_comap {V U : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup U] [Module ℚ U] (k : ℤ) (e : V ≃ₗ[ℚ] U)
    (F : DecreasingFiltration ℂ (Carrier V)) (G : DecreasingFiltration ℂ (Carrier U))
    (hpure : IsPure k F)
    (hF : ∀ p : ℤ, F.step p=(G.step p).comap (e.toLinearMap.baseChange ℂ)) :
    IsPure k G := by
  intro p
  apply (Submodule.orderIsoMapComap (e.baseChange ℚ ℂ V U)).symm.isCompl_iff.mpr
  have h := hpure p
  rw [hF p,hF (k-p+1)] at h
  change IsCompl ((G.step p).comap (e.baseChange ℚ ℂ V U).toLinearMap)
    (conjSubmodule ((G.step (k-p+1)).comap (e.baseChange ℚ ℂ V U).toLinearMap)) at h
  rw [conjSubmodule_comap_baseChangeEquiv] at h
  exact h

namespace FilteredRationalCochainComplex

def HasThreeFiltrationCriterion (C : FilteredRationalCochainComplex.{u}) : Prop :=
  ∀ r : ℕ, (∀ s : ℕ, s < r → C.PageStrictness s) → ∀ a n p : ℤ,
    (C.pageDirectHodge r a n).step p=(C.pageInductiveHodge r a n).step p ∧
      (C.pageInductiveHodge r a n).step p=C.pageDualHodgeStep r a n p

theorem HasThreeFiltrationCriterion.toPageCriterion {C : FilteredRationalCochainComplex.{u}}
    (hC : C.HasThreeFiltrationCriterion) : C.HasDelignePageCriterion :=
  fun r hstrict a n p => (hC r hstrict a n p).1

theorem finiteStableHodge_comap (C : FilteredRationalCochainComplex.{u})
    (r : ℕ) (a n p : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    ((C.stableInducedHodge a n).step p).comap
      ((C.pageStabilityEquiv r a n hZ hB).toLinearMap.baseChange ℂ)=
    ((C.cohomologyGradedHodge a n).step p).comap
      ((C.pageGradedHomologyEquiv r a n hZ hB).toLinearMap.baseChange ℂ) := by
  change (((C.cohomologyGradedHodge a n).step p).comap
    ((C.stablePageGradedHomologyEquiv a n).toLinearMap.baseChange ℂ)).comap
      ((C.pageStabilityEquiv r a n hZ hB).toLinearMap.baseChange ℂ)=_
  rw [← Submodule.comap_comp,← LinearMap.baseChange_comp]
  rfl

end FilteredRationalCochainComplex

namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

theorem cohomologyGraded_isPure_from_criterion
    (hcriterion : H.filtered.HasThreeFiltrationCriterion) (a n : ℤ) :
    IsPure (a+n) (H.filtered.cohomologyGradedHodge a n) := by
  obtain ⟨R,hR⟩ := H.filtered.eventually_stable a n
  let r := max R 2
  have hr : 2 ≤ r := le_max_right _ _
  obtain ⟨hZ,hB⟩ := hR r (le_max_left _ _)
  have hstate := H.pageStrictness_purity_zero_from_criterion hcriterion.toPageCriterion
  have hpure := (hstate r).2 hr |>.1 a n |>.2
  have hthree := hcriterion r (fun s _ => (hstate s).1)
  apply isPure_of_equiv_comap (a+n) (H.filtered.pageGradedHomologyEquiv r a n hZ hB)
    (H.filtered.pageInductiveHodge r a n) (H.filtered.cohomologyGradedHodge a n) hpure
  intro p
  have hcmp := H.filtered.pageThreeFiltrations_stable_comparison r a n p hZ hB
  rw [(hthree a n p).1] at hcmp
  rw [← (hthree a n p).2] at hcmp
  have he := le_antisymm hcmp.2 hcmp.1
  exact he.symm.trans (H.filtered.finiteStableHodge_comap r a n p hZ hB)

/-- The actual mathlib homology carrier, with W'_k=W_{k-n} and induced F. -/
def cohomologyMixed_from_criterion
    (hcriterion : H.filtered.HasThreeFiltrationCriterion) (n : ℤ) :
    MixedHodgeStructure (H.filtered.complex.homology n) where
  weight := (H.filtered.cohomologyWeight n).shift (-n)
  hodge := H.filtered.cohomologyHodge n
  graded_pure := by
    intro k p
    have hden : k-1+(-n)=k+(-n)-1 := by omega
    have hweight : k+(-n)+n=k := by omega
    have hindex : k-p+1=(k+(-n)+n)-p+1 := by omega
    have hpure := H.cohomologyGraded_isPure_from_criterion hcriterion (k+(-n)) n p
    change IsCompl
      ((((H.filtered.cohomologyHodge n).step p).comap
        (((H.filtered.cohomologyWeight n).step (k+(-n))).subtype.baseChange ℂ)).map
          (complexGradedProjection ((H.filtered.cohomologyWeight n).step (k+(-n)))
            ((H.filtered.cohomologyWeight n).step (k-1+(-n)))))
      (conjSubmodule
        ((((H.filtered.cohomologyHodge n).step (k-p+1)).comap
          (((H.filtered.cohomologyWeight n).step (k+(-n))).subtype.baseChange ℂ)).map
            (complexGradedProjection ((H.filtered.cohomologyWeight n).step (k+(-n)))
              ((H.filtered.cohomologyWeight n).step (k-1+(-n))))))
    rw [hden,hindex]
    exact hpure

@[simp] theorem cohomologyMixed_from_criterion_weight_step
    (hcriterion : H.filtered.HasThreeFiltrationCriterion) (n k : ℤ) :
    (H.cohomologyMixed_from_criterion hcriterion n).weight.step k=
      (H.filtered.cohomologyWeight n).step (k-n) := rfl

@[simp] theorem cohomologyMixed_from_criterion_hodge_step
    (hcriterion : H.filtered.HasThreeFiltrationCriterion) (n p : ℤ) :
    (H.cohomologyMixed_from_criterion hcriterion n).hodge.step p=
      (H.filtered.cohomologyHodge n).step p := rfl

def cohomologyMixedMorphism_from_criterion {J : NormalizedRationalMixedHodgeComplex.{u}}
    (hH : H.filtered.HasThreeFiltrationCriterion) (hJ : J.filtered.HasThreeFiltrationCriterion)
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    MixedHodgeMorphism (H.cohomologyMixed_from_criterion hH n)
      (J.cohomologyMixed_from_criterion hJ n) where
  linear := f.cohomologyLinear n
  weight_preserves k := f.cohomologyLinear_preserves_weight n (k-n)
  hodge_preserves := f.cohomologyLinear_preserves_hodge n

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
