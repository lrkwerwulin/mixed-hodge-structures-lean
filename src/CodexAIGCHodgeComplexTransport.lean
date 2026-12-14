import CodexAIGCRationalHodgeComplex
import CodexAIGCFilteredHomologyComparison
import CodexAIGCHodgeComplexCohomology
import CodexAIGCSpectralStrictTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace HodgeFilteredRationalCochainComplex

/-- An actual complex isomorphism preserving both directions of the Hodge filtration. -/
structure Iso (C D : HodgeFilteredRationalCochainComplex.{u}) where
  complexIso : C.complex ≅ D.complex
  hodge_step : ∀ i p : ℤ, (C.hodge i).step p = ((D.hodge i).step p).comap
    ((Hom.isoApp complexIso i).toLinearEquiv.toLinearMap.baseChange ℂ)

namespace Iso
variable {C D : HodgeFilteredRationalCochainComplex.{u}} (e : Iso C D)

abbrev component (i : ℤ) := (Hom.isoApp e.complexIso i).toLinearEquiv
abbrev complexComponent (i : ℤ) := (e.component i).baseChange ℚ ℂ _ _

def hom : Map C D where
  chainMap := e.complexIso.hom
  hodge_preserves := by
    intro i p
    rintro z ⟨x,hx,rfl⟩
    rw [e.hodge_step i p] at hx
    exact hx

def inv : Map D C where
  chainMap := e.complexIso.inv
  hodge_preserves := by
    intro i p
    rintro z ⟨x,hx,rfl⟩
    rw [e.hodge_step i p]
    change e.complexComponent i ((e.complexComponent i).symm x) ∈ (D.hodge i).step p
    simpa using hx

def symm : Iso D C where
  complexIso := e.complexIso.symm
  hodge_step := by
    intro i p
    ext x
    change x ∈ (D.hodge i).step p ↔
      (e.complexComponent i).symm x ∈ (C.hodge i).step p
    rw [e.hodge_step i p]
    change x ∈ (D.hodge i).step p ↔
      e.complexComponent i ((e.complexComponent i).symm x) ∈ (D.hodge i).step p
    rw [LinearEquiv.apply_symm_apply]
/-- Actual mathlib homology isomorphism, including its canonical map. -/
def cohomologyEquiv (n : ℤ) : C.complex.homology n ≃ₗ[ℚ] D.complex.homology n :=
  ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n).mapIso e.complexIso).toLinearEquiv

theorem cohomologyEquiv_hom (n : ℤ) :
    (e.cohomologyEquiv n).toLinearMap = e.hom.cohomologyLinear n :=
  (e.hom.toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n).symm

theorem cohomologyEquiv_inv (n : ℤ) :
    (e.cohomologyEquiv n).symm.toLinearMap = e.inv.cohomologyLinear n :=
  (e.inv.toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n).symm

/-- The actual cohomology Hodge filtration is transported by the complex isomorphism. -/
theorem cohomologyHodge_step (n p : ℤ) :
    (C.cohomologyHodge n).step p = ((D.cohomologyHodge n).step p).comap
      ((e.cohomologyEquiv n).toLinearMap.baseChange ℂ) := by
  ext x
  constructor
  · intro hx
    change ((e.cohomologyEquiv n).toLinearMap.baseChange ℂ) x ∈ (D.cohomologyHodge n).step p
    rw [e.cohomologyEquiv_hom]
    exact e.hom.cohomologyLinear_preserves_hodge n p ⟨x,hx,rfl⟩
  · intro hx
    have h := e.inv.cohomologyLinear_preserves_hodge n p ⟨_,hx,rfl⟩
    rw [← e.cohomologyEquiv_inv] at h
    change (((e.cohomologyEquiv n).baseChange ℚ ℂ _ _).symm)
      (((e.cohomologyEquiv n).baseChange ℚ ℂ _ _) x) ∈ (C.cohomologyHodge n).step p at h
    simpa using h

include e in
theorem cohomology_isPure (m n : ℤ) (h : IsPure (m+n) (C.cohomologyHodge n)) :
    IsPure (m+n) (D.cohomologyHodge n) :=
  isPure_of_equiv_comap (m+n) (e.cohomologyEquiv n) _ _ h (e.cohomologyHodge_step n)

theorem hodge_step_map_inv (i p : ℤ) :
    ((D.hodge i).step p).map (e.complexComponent i).symm.toLinearMap = (C.hodge i).step p := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [e.hodge_step i p]
    change e.complexComponent i ((e.complexComponent i).symm y) ∈ (D.hodge i).step p
    simpa using hy
  · intro hx
    refine ⟨e.complexComponent i x,?_,(e.complexComponent i).symm_apply_apply x⟩
    rw [e.hodge_step i p] at hx
    exact hx

include e in
 theorem isRationalHodgeComplex (m : ℤ) (h : IsRationalHodgeComplex m C) :
    IsRationalHodgeComplex m D where
  bounded_below := by
    obtain ⟨N,hN⟩ := h.bounded_below
    letI := hN
    exact ⟨N,CochainComplex.isStrictlyGE_of_iso e.complexIso N⟩
  finite_cohomology := by
    intro n
    letI := h.finite_cohomology n
    exact FiniteDimensional.of_injective (e.cohomologyEquiv n).symm.toLinearMap
      (e.cohomologyEquiv n).symm.injective
  strict_differential := by
    intro i p
    apply strict_transport (e.complexComponent i).symm (e.complexComponent (i+1)).symm
      _ _ _ _ _ _ _ (e.hodge_step_map_inv i p) (e.hodge_step_map_inv (i+1) p)
      (h.strict_differential i p)
    have hn := congrArg (fun t => t.hom) (e.complexIso.inv.comm i (i+1)).symm
    have hb := congrArg (fun t => t.baseChange ℂ) hn
    simpa only [ModuleCat.hom_comp,LinearMap.baseChange_comp] using! hb
  pure_cohomology := fun n => e.cohomology_isPure m n (h.pure_cohomology n)

end Iso
end HodgeFilteredRationalCochainComplex
end CodexAIGC.MixedHodge




