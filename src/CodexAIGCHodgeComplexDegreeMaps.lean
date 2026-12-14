import CodexAIGCHodgeComplexTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.HodgeFilteredRationalCochainComplex
open CategoryTheory Complexification

/-- A local map of actual three-term complexes; the cohomology degrees may differ. -/
structure DegreeMap (C D : HodgeFilteredRationalCochainComplex.{u}) (n m : ℤ) where
  shortMap : C.complex.sc' (n-1) n (n+1) ⟶ D.complex.sc' (m-1) m (m+1)
  hodge_preserves : (C.hodge n).Preserves (D.hodge m) (shortMap.τ₂.hom.baseChange ℂ)

namespace DegreeMap
variable {C D : HodgeFilteredRationalCochainComplex.{u}} {n m : ℤ}

abbrev cyclesLinear (f : DegreeMap C D n m) :
    C.toDoubleFiltered.cochainCycles n →ₗ[ℚ] D.toDoubleFiltered.cochainCycles m :=
  (f.shortMap.τ₂.hom.comp (C.toDoubleFiltered.cochainCycles n).subtype).codRestrict _ (fun x => by
    change (D.complex.d m (m+1)).hom (f.shortMap.τ₂.hom x.val)=0
    have h := congrArg (fun t => t.hom x.val) f.shortMap.comm₂₃
    change (D.complex.d m (m+1)).hom (f.shortMap.τ₂.hom x.val)=
      f.shortMap.τ₃.hom ((C.complex.d n (n+1)).hom x.val) at h
    erw [h,x.property,map_zero])

theorem cyclesLinear_subtype (f : DegreeMap C D n m) :
    (D.toDoubleFiltered.cochainCycles m).subtype.comp f.cyclesLinear =
      f.shortMap.τ₂.hom.comp (C.toDoubleFiltered.cochainCycles n).subtype := rfl

theorem cyclesLinear_incoming (f : DegreeMap C D n m) :
    f.cyclesLinear.comp (C.toDoubleFiltered.cochainIncoming n) =
      (D.toDoubleFiltered.cochainIncoming m).comp f.shortMap.τ₁.hom := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (congrArg (fun t => t.hom x) f.shortMap.comm₁₂).symm

def quotientLinear (f : DegreeMap C D n m) :
    C.toDoubleFiltered.CochainCohomology n →ₗ[ℚ] D.toDoubleFiltered.CochainCohomology m :=
  (LinearMap.range (C.toDoubleFiltered.cochainIncoming n)).mapQ
    (LinearMap.range (D.toDoubleFiltered.cochainIncoming m)) f.cyclesLinear (by
      rintro x ⟨y,rfl⟩
      refine ⟨f.shortMap.τ₁.hom y,?_⟩
      exact (congrArg (fun l => l y) f.cyclesLinear_incoming).symm)

def cohomologyLinear (f : DegreeMap C D n m) :
    C.complex.homology n →ₗ[ℚ] D.complex.homology m :=
  (D.toDoubleFiltered.cochainCohomologyIso m).toLinearEquiv.toLinearMap.comp
    (f.quotientLinear.comp (C.toDoubleFiltered.cochainCohomologyIso n).toLinearEquiv.symm.toLinearMap)

theorem cohomologyLinear_projection (f : DegreeMap C D n m) :
    f.cohomologyLinear.comp (C.toDoubleFiltered.cohomologyProjection n) =
      (D.toDoubleFiltered.cohomologyProjection m).comp f.cyclesLinear := by
  ext x
  change (D.toDoubleFiltered.cochainCohomologyIso m).toLinearEquiv
    (f.quotientLinear ((C.toDoubleFiltered.cochainCohomologyIso n).toLinearEquiv.symm
      ((C.toDoubleFiltered.cochainCohomologyIso n).toLinearEquiv
        ((LinearMap.range (C.toDoubleFiltered.cochainIncoming n)).mkQ x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem cohomologyLinear_preserves_hodge (f : DegreeMap C D n m) :
    (C.cohomologyHodge n).Preserves (D.cohomologyHodge m) (f.cohomologyLinear.baseChange ℂ) := by
  intro p
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨f.cyclesLinear.baseChange ℂ z,?_,?_⟩
  · change ((D.toDoubleFiltered.cochainCycles m).subtype.baseChange ℂ)
      (f.cyclesLinear.baseChange ℂ z) ∈ (D.hodge m).step p
    have hn := congrArg (fun l => l.baseChange ℂ) f.cyclesLinear_subtype
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    rw [← LinearMap.comp_apply,hn,LinearMap.comp_apply]
    exact f.hodge_preserves p ⟨_,hz,rfl⟩
  · have hn := congrArg (fun l => l.baseChange ℂ) f.cohomologyLinear_projection
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    exact (congrArg (fun l => l z) hn).symm

/-- This is mathlib's genuine short-complex homology map, in explicit quotient coordinates. -/
def homologyMapData (f : DegreeMap C D n m) :
    ShortComplex.LeftHomologyMapData f.shortMap
      (C.complex.sc' (n-1) n (n+1)).moduleCatLeftHomologyData
      (D.complex.sc' (m-1) m (m+1)).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom f.cyclesLinear
  φH := ModuleCat.ofHom f.quotientLinear
  commi := by apply ModuleCat.hom_ext; exact f.cyclesLinear_subtype
  commf' := by apply ModuleCat.hom_ext; exact f.cyclesLinear_incoming
  commπ := by apply ModuleCat.hom_ext; ext x; rfl

theorem cohomologyLinear_eq (f : DegreeMap C D n m) :
    ModuleCat.ofHom f.cohomologyLinear =
      (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap f.shortMap ≫
          (D.complex.homologyIsoSc' (m-1) m (m+1) (by simp) (by simp)).inv := by
  rw [f.homologyMapData.homologyMap_eq]
  rfl
end DegreeMap
/-- Actual short-complex isomorphism, with the Hodge filtration on its middle term. -/
structure DegreeIso (C D : HodgeFilteredRationalCochainComplex.{u}) (n m : ℤ) where
  shortIso : C.complex.sc' (n-1) n (n+1) ≅ D.complex.sc' (m-1) m (m+1)
  hodge_step : ∀ p : ℤ, (C.hodge n).step p = ((D.hodge m).step p).comap
    ((ShortComplex.π₂.mapIso shortIso).toLinearEquiv.toLinearMap.baseChange ℂ)

namespace DegreeIso
variable {C D : HodgeFilteredRationalCochainComplex.{u}} {n m : ℤ} (e : DegreeIso C D n m)
abbrev middle := (ShortComplex.π₂.mapIso e.shortIso).toLinearEquiv
abbrev complexMiddle := e.middle.baseChange ℚ ℂ _ _

def hom : DegreeMap C D n m where
  shortMap := e.shortIso.hom
  hodge_preserves := by
    intro p
    rintro x ⟨y,hy,rfl⟩
    rw [e.hodge_step p] at hy
    exact hy

def inv : DegreeMap D C m n where
  shortMap := e.shortIso.inv
  hodge_preserves := by
    intro p
    rintro x ⟨y,hy,rfl⟩
    rw [e.hodge_step p]
    change e.complexMiddle (e.complexMiddle.symm y) ∈ (D.hodge m).step p
    simpa using hy

def cohomologyEquiv : C.complex.homology n ≃ₗ[ℚ] D.complex.homology m :=
  ((C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)) ≪≫
    (ShortComplex.homologyFunctor (ModuleCat.{u} ℚ)).mapIso e.shortIso ≪≫
      (D.complex.homologyIsoSc' (m-1) m (m+1) (by simp) (by simp)).symm).toLinearEquiv

theorem cohomologyEquiv_hom : e.cohomologyEquiv.toLinearMap=e.hom.cohomologyLinear := by
  exact (congrArg ModuleCat.Hom.hom e.hom.cohomologyLinear_eq).symm

theorem cohomologyEquiv_inv : e.cohomologyEquiv.symm.toLinearMap=e.inv.cohomologyLinear := by
  exact (congrArg ModuleCat.Hom.hom e.inv.cohomologyLinear_eq).symm

theorem cohomologyHodge_step (p : ℤ) :
    (C.cohomologyHodge n).step p = ((D.cohomologyHodge m).step p).comap
      (e.cohomologyEquiv.toLinearMap.baseChange ℂ) := by
  ext x
  constructor
  · intro hx
    change (e.cohomologyEquiv.toLinearMap.baseChange ℂ) x ∈ (D.cohomologyHodge m).step p
    rw [e.cohomologyEquiv_hom]
    exact e.hom.cohomologyLinear_preserves_hodge p ⟨x,hx,rfl⟩
  · intro hx
    have h := e.inv.cohomologyLinear_preserves_hodge p ⟨_,hx,rfl⟩
    rw [← e.cohomologyEquiv_inv] at h
    change ((e.cohomologyEquiv.baseChange ℚ ℂ _ _).symm)
      ((e.cohomologyEquiv.baseChange ℚ ℂ _ _) x) ∈ (C.cohomologyHodge n).step p at h
    simpa using h

include e in
 theorem cohomology_isPure (k : ℤ) (h : IsPure k (C.cohomologyHodge n)) :
    IsPure k (D.cohomologyHodge m) :=
  isPure_of_equiv_comap k e.cohomologyEquiv _ _ h e.cohomologyHodge_step

end DegreeIso
end CodexAIGC.MixedHodge.HodgeFilteredRationalCochainComplex




