import CodexAIGCRationalHodgePages
import CodexAIGCPureCohomology

/-! Purity of the actual E2 page with its inductive Hodge filtration.
The equality with the direct filtration is a separate strictness argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification
namespace FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

def spectralIncomingNumerator (r : ℕ) (a n : ℤ) :
    C.spectralCycles r (a+(r:ℤ)) (n-1) →ₗ[ℚ] C.spectralCycles r a n :=
  numeratorMap _ _ (C.complex.d (n-1) n).hom (C.incoming_preserves_cycles r a n)

theorem spectralIncomingNumerator_subtype (r : ℕ) (a n : ℤ) :
    (C.spectralCycles r a n).subtype.comp (C.spectralIncomingNumerator r a n)=
      (C.complex.d (n-1) n).hom.comp (C.spectralCycles r (a+(r:ℤ)) (n-1)).subtype := rfl

theorem spectralIncoming_preserves_directHodge (r : ℕ) (a n : ℤ) :
    (C.pageDirectHodge r (a+(r:ℤ)) (n-1)).Preserves (C.pageDirectHodge r a n)
      ((C.spectralIncoming r a n).baseChange ℂ) := by
  intro p
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨(C.spectralIncomingNumerator r a n).baseChange ℂ z,?_,?_⟩
  · change ((C.spectralCycles r a n).subtype.baseChange ℂ)
      ((C.spectralIncomingNumerator r a n).baseChange ℂ z) ∈ (C.hodge n).step p
    have hn := congrArg (fun l => l.baseChange ℂ) (C.spectralIncomingNumerator_subtype r a n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    rw [← LinearMap.comp_apply,hn,LinearMap.comp_apply]
    exact C.hodge_preserves (n-1) n p ⟨_,hz,rfl⟩
  · exact (congrArg (fun l => l z) (complexGradedMap_naturality _ _ _ _ _
      (C.incoming_preserves_cycles r a n) (C.incoming_preserves_boundaries r a n))).symm

end FilteredRationalCochainComplex

namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

def eOneIncomingSource (a n : ℤ) :
    PureHodgeStructure (H.filtered.SpectralPage 1 (a+1) (n-1)) (a+n) :=
  (H.eOnePure (a+1) (n-1)).reweight (by omega)

def eOneIncomingMorphism (a n : ℤ) :
    PureHodgeMorphism (H.eOneIncomingSource a n) (H.eOnePure a n) where
  linear := H.filtered.spectralIncoming 1 a n
  preserves := by
    intro p
    unfold eOneIncomingSource
    rw [PureHodgeStructure.reweight_hodge_step,eOnePure_hodge_step,eOnePure_hodge_step]
    exact H.filtered.spectralIncoming_preserves_directHodge 1 a n p

def eOneCohomologyPure (a n : ℤ) :
    PureHodgeStructure (H.filtered.PageCohomology 1 a n) (a+n) :=
  pureCohomology (H.eOneIncomingSource a n) (H.eOnePure a n)
    (H.eOneDifferentialTarget a n) (H.eOneIncomingMorphism a n)
    (H.eOneDifferentialMorphism a n) (H.filtered.spectralDifferential_comp_incoming 1 a n)

@[simp] theorem eOneCohomologyPure_hodge_step (a n p : ℤ) :
    (H.eOneCohomologyPure a n).hodge.step p=
      (H.filtered.pageHomologyHodge 1 a n (H.filtered.pageInductiveHodge 1 a n)).step p := by
  change (((H.eOnePure a n).hodge.step p).comap
      ((H.filtered.pageCycles 1 a n).subtype.baseChange ℂ)).map
        ((LinearMap.range (H.filtered.pageIncomingToCycles 1 a n)).mkQ.baseChange ℂ)=_
  rw [eOnePure_hodge_step,(H.filtered.pageThreeFiltrations_one a n p).1]
  rfl

instance eTwo_finiteDimensional (a n : ℤ) :
    FiniteDimensional ℚ (H.filtered.SpectralPage 2 a n) :=
  (H.filtered.nextPageEquiv 1 a n).symm.finiteDimensional

def eTwoPure (a n : ℤ) : PureHodgeStructure (H.filtered.SpectralPage 2 a n) (a+n) :=
  (H.eOneCohomologyPure a n).transport (H.filtered.nextPageEquiv 1 a n)

@[simp] theorem eTwoPure_hodge_step (a n p : ℤ) :
    (H.eTwoPure a n).hodge.step p=(H.filtered.pageInductiveHodge 2 a n).step p := by
  unfold eTwoPure
  rw [PureHodgeStructure.transport_hodge_step,eOneCohomologyPure_hodge_step]
  rfl

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
