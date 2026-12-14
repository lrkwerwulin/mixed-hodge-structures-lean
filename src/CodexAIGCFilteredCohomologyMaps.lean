import CodexAIGCSpectralConvergence

/-! Actual cohomology maps of double-filtered rational cochain complexes,
defined through cycles modulo boundaries and transported to mathlib homology.
Filtration preservation is proved from the chain map, without strictness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
namespace Map
variable {C D E : FilteredRationalCochainComplex.{u}}

def cochainCyclesLinear (f : Map C D) (n : ℤ) : C.cochainCycles n →ₗ[ℚ] D.cochainCycles n :=
  ((f.chainMap.f n).hom.comp (C.cochainCycles n).subtype).codRestrict _ (fun x => by
    change (D.complex.d n (n+1)).hom ((f.chainMap.f n).hom x.val)=0
    have h := congrArg (fun t : C.complex.X n ⟶ D.complex.X (n+1) => t.hom x.val)
      (f.chainMap.comm n (n+1))
    change (D.complex.d n (n+1)).hom ((f.chainMap.f n).hom x.val)=
      (f.chainMap.f (n+1)).hom ((C.complex.d n (n+1)).hom x.val) at h
    rw [h,x.property,map_zero])

theorem cochainCyclesLinear_subtype (f : Map C D) (n : ℤ) :
    (D.cochainCycles n).subtype.comp (f.cochainCyclesLinear n)=
      (f.chainMap.f n).hom.comp (C.cochainCycles n).subtype := rfl

theorem cochainCyclesLinear_incoming (f : Map C D) (n : ℤ) :
    (f.cochainCyclesLinear n).comp (C.cochainIncoming n)=
      (D.cochainIncoming n).comp (f.chainMap.f (n-1)).hom := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (congrArg (fun t : C.complex.X (n-1) ⟶ D.complex.X n => t.hom x)
    (f.chainMap.comm (n-1) n)).symm

def quotientCohomologyLinear (f : Map C D) (n : ℤ) :
    C.CochainCohomology n →ₗ[ℚ] D.CochainCohomology n :=
  (LinearMap.range (C.cochainIncoming n)).mapQ (LinearMap.range (D.cochainIncoming n))
    (f.cochainCyclesLinear n) (by
      rintro x ⟨y,rfl⟩
      refine ⟨(f.chainMap.f (n-1)).hom y,?_⟩
      exact (congrArg (fun l => l y) (f.cochainCyclesLinear_incoming n)).symm)

def cohomologyLinear (f : Map C D) (n : ℤ) : C.complex.homology n →ₗ[ℚ] D.complex.homology n :=
  (D.cochainCohomologyIso n).toLinearEquiv.toLinearMap.comp
    ((f.quotientCohomologyLinear n).comp (C.cochainCohomologyIso n).toLinearEquiv.symm.toLinearMap)

theorem cohomologyLinear_projection (f : Map C D) (n : ℤ) :
    (f.cohomologyLinear n).comp (C.cohomologyProjection n)=
      (D.cohomologyProjection n).comp (f.cochainCyclesLinear n) := by
  apply LinearMap.ext
  intro x
  change (D.cochainCohomologyIso n).toLinearEquiv
    (f.quotientCohomologyLinear n ((C.cochainCohomologyIso n).toLinearEquiv.symm
      ((C.cochainCohomologyIso n).toLinearEquiv
        ((LinearMap.range (C.cochainIncoming n)).mkQ x)))) =
    (D.cochainCohomologyIso n).toLinearEquiv
      ((LinearMap.range (D.cochainIncoming n)).mkQ (f.cochainCyclesLinear n x))
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem cohomologyLinear_preserves_weight (f : Map C D) (n a : ℤ) :
    ((C.cohomologyWeight n).step a).map (f.cohomologyLinear n) ≤
      (D.cohomologyWeight n).step a := by
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨f.cochainCyclesLinear n z,?_,?_⟩
  · exact f.weight_preserves n a ⟨z.val,hz,rfl⟩
  · exact (congrArg (fun l => l z) (f.cohomologyLinear_projection n)).symm

theorem cohomologyLinear_preserves_hodge (f : Map C D) (n : ℤ) :
    (C.cohomologyHodge n).Preserves (D.cohomologyHodge n)
      ((f.cohomologyLinear n).baseChange ℂ) := by
  intro p
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨(f.cochainCyclesLinear n).baseChange ℂ z,?_,?_⟩
  · change ((D.cochainCycles n).subtype.baseChange ℂ)
      ((f.cochainCyclesLinear n).baseChange ℂ z) ∈ (D.hodge n).step p
    have hn := congrArg (fun l => l.baseChange ℂ) (f.cochainCyclesLinear_subtype n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    rw [← LinearMap.comp_apply,hn,LinearMap.comp_apply]
    exact f.hodge_preserves n p ⟨_,hz,rfl⟩
  · have hn := congrArg (fun l => l.baseChange ℂ) (f.cohomologyLinear_projection n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hn
    exact (congrArg (fun l => l z) hn).symm

@[simp] theorem cochainCyclesLinear_id (C : FilteredRationalCochainComplex.{u}) (n : ℤ) :
    (id C).cochainCyclesLinear n=LinearMap.id := by
  apply LinearMap.ext
  intro x
  rfl

@[simp] theorem cochainCyclesLinear_comp (g : Map D E) (f : Map C D) (n : ℤ) :
    (comp g f).cochainCyclesLinear n=(g.cochainCyclesLinear n).comp (f.cochainCyclesLinear n) := by
  apply LinearMap.ext
  intro x
  rfl

@[simp] theorem cohomologyLinear_id (C : FilteredRationalCochainComplex.{u}) (n : ℤ) :
    (id C).cohomologyLinear n=LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := C.cohomologyProjection_surjective n x
  have h := congrArg (fun l => l z) ((id C).cohomologyLinear_projection n)
  simpa using h

@[simp] theorem cohomologyLinear_comp (g : Map D E) (f : Map C D) (n : ℤ) :
    (comp g f).cohomologyLinear n=(g.cohomologyLinear n).comp (f.cohomologyLinear n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := C.cohomologyProjection_surjective n x
  have hgf := congrArg (fun l => l z) ((comp g f).cohomologyLinear_projection n)
  have hf := congrArg (fun l => l z) (f.cohomologyLinear_projection n)
  have hg := congrArg (fun l => l (f.cochainCyclesLinear n z)) (g.cohomologyLinear_projection n)
  change (comp g f).cohomologyLinear n (C.cohomologyProjection n z)=
    g.cohomologyLinear n (f.cohomologyLinear n (C.cohomologyProjection n z))
  change f.cohomologyLinear n (C.cohomologyProjection n z)=
    D.cohomologyProjection n (f.cochainCyclesLinear n z) at hf
  rw [hf]
  exact hgf.trans hg.symm

end Map

def cohomologyFunctor (n : ℤ) : FilteredRationalCochainComplex.{u} ⥤ ModuleCat.{u} ℚ where
  obj C := C.complex.homology n
  map f := ModuleCat.ofHom (f.cohomologyLinear n)
  map_id C := by apply ModuleCat.hom_ext; exact Map.cohomologyLinear_id C n
  map_comp f g := by apply ModuleCat.hom_ext; exact Map.cohomologyLinear_comp g f n

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
