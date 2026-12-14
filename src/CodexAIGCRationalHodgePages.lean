import CodexAIGCEOneHodgeComparison
import CodexAIGCTateTwist
import CodexAIGCPureDual
import CodexAIGCPureMorphisms

/-! Actual E1 pure structures and the strict first differential of normalized
rational mixed Hodge complexes. Later-page purity and E2 degeneration are
separate proof tasks; neither is included in the definition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification
namespace FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

def spectralDifferentialNumerator (r : ℕ) (a n : ℤ) :
    C.spectralCycles r a n →ₗ[ℚ] C.spectralCycles r (a-(r:ℤ)) (n+1) :=
  numeratorMap (C.spectralCycles r a n) (C.spectralCycles r (a-(r:ℤ)) (n+1))
    (C.complex.d n (n+1)).hom (C.differential_preserves_spectralCycles r a n)

theorem spectralDifferentialNumerator_subtype (r : ℕ) (a n : ℤ) :
    (C.spectralCycles r (a-(r:ℤ)) (n+1)).subtype.comp
      (C.spectralDifferentialNumerator r a n)=
    (C.complex.d n (n+1)).hom.comp (C.spectralCycles r a n).subtype := rfl

theorem spectralDifferential_complex_projection (r : ℕ) (a n : ℤ) :
    ((C.spectralDifferential r a n).baseChange ℂ).comp
      (complexGradedProjection (C.spectralCycles r a n) (C.spectralBoundaries r a n)) =
    (complexGradedProjection (C.spectralCycles r (a-(r:ℤ)) (n+1))
      (C.spectralBoundaries r (a-(r:ℤ)) (n+1))).comp
        ((C.spectralDifferentialNumerator r a n).baseChange ℂ) :=
  complexGradedMap_naturality _ _ _ _ _
    (C.differential_preserves_spectralCycles r a n)
    (C.differential_preserves_spectralBoundaries r a n)

/-- All ambient-induced page differentials preserve the direct filtration. -/
theorem spectralDifferential_preserves_directHodge (r : ℕ) (a n : ℤ) :
    (C.pageDirectHodge r a n).Preserves (C.pageDirectHodge r (a-(r:ℤ)) (n+1))
      ((C.spectralDifferential r a n).baseChange ℂ) := by
  intro p
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨(C.spectralDifferentialNumerator r a n).baseChange ℂ z,?_,?_⟩
  · change ((C.spectralCycles r (a-(r:ℤ)) (n+1)).subtype.baseChange ℂ)
      ((C.spectralDifferentialNumerator r a n).baseChange ℂ z) ∈ (C.hodge (n+1)).step p
    have hn := congrArg (fun l => l.baseChange ℂ)
      (C.spectralDifferentialNumerator_subtype r a n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    rw [← LinearMap.comp_apply,hn,LinearMap.comp_apply]
    exact C.hodge_preserves n (n+1) p ⟨_,hz,rfl⟩
  · exact (congrArg (fun l => l z) (C.spectralDifferential_complex_projection r a n)).symm

end FilteredRationalCochainComplex

namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

instance eOne_finiteDimensional (a n : ℤ) :
    FiniteDimensional ℚ (H.filtered.SpectralPage 1 a n) :=
  (H.filtered.eOneHomologyEquiv a n).symm.finiteDimensional

/-- The actual E1 page has weight a+n, equivalently weight q in E1^{p,q}. -/
def eOnePure (a n : ℤ) : PureHodgeStructure (H.filtered.SpectralPage 1 a n) (a+n) :=
  (H.gradedCohomologyPure a n).transport (H.filtered.eOneHomologyEquiv a n)

@[simp] theorem eOnePure_hodge_step (a n p : ℤ) :
    (H.eOnePure a n).hodge.step p=(H.filtered.pageDirectHodge 1 a n).step p :=
  (H.filtered.eOneHodgeComparison a n p).symm

def eOneDifferentialTarget (a n : ℤ) :
    PureHodgeStructure (H.filtered.SpectralPage 1 (a-1) (n+1)) (a+n) :=
  (H.eOnePure (a-1) (n+1)).reweight (by omega)

def eOneDifferentialMorphism (a n : ℤ) :
    PureHodgeMorphism (H.eOnePure a n) (H.eOneDifferentialTarget a n) where
  linear := H.filtered.spectralDifferential 1 a n
  preserves := by
    intro p
    unfold eOneDifferentialTarget
    rw [PureHodgeStructure.reweight_hodge_step,eOnePure_hodge_step,eOnePure_hodge_step]
    exact H.filtered.spectralDifferential_preserves_directHodge 1 a n p

/-- d1 strictness is derived from E1 purity, rather than postulated. -/
theorem eOneDifferential_strict (a n p : ℤ) :
    FilteredLinearMap.Strict ((H.filtered.spectralDifferential 1 a n).baseChange ℂ)
      ((H.filtered.pageDirectHodge 1 a n).step p)
      ((H.filtered.pageDirectHodge 1 (a-1) (n+1)).step p) := by
  have h := (H.eOneDifferentialMorphism a n).strict_hodge_step p
  simpa [eOneDifferentialMorphism,eOneDifferentialTarget] using h

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
