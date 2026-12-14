import CodexAIGCGenericSpectralConvergence
import CodexAIGCGenericSpectralMaps
import CodexAIGCGradedDetection
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex.Map
open CategoryTheory
variable {K : Type v} [Field K] {C D E : WeightedCochainComplex.{u} K}

def cochainCyclesLinear (f : Map C D) (n : ℤ) : C.cochainCycles n →ₗ[K] D.cochainCycles n :=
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
    C.CochainCohomology n →ₗ[K] D.CochainCohomology n :=
  (LinearMap.range (C.cochainIncoming n)).mapQ (LinearMap.range (D.cochainIncoming n))
    (f.cochainCyclesLinear n) (by
      rintro x ⟨y,rfl⟩
      refine ⟨(f.chainMap.f (n-1)).hom y,?_⟩
      exact (congrArg (fun l => l y) (f.cochainCyclesLinear_incoming n)).symm)

def cohomologyLinear (f : Map C D) (n : ℤ) : C.complex.homology n →ₗ[K] D.complex.homology n :=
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


def cohomologyGradedMap (f : Map C D) (a n : ℤ) :
    (C.cohomologyWeight n).Graded a →ₗ[K] (D.cohomologyWeight n).Graded a :=
  filteredGradedMap (C.cohomologyWeight n) (D.cohomologyWeight n)
    (f.cohomologyLinear n) (f.cohomologyLinear_preserves_weight n) a

 theorem preserves_stableCycles (f : Map C D) (a n : ℤ) (x : C.complex.X n)
    (hx : x ∈ C.stableCycles a n) : (f.chainMap.f n).hom x ∈ D.stableCycles a n := by
  refine ⟨f.weight_preserves n a ⟨x,hx.1,rfl⟩,?_⟩
  change (D.complex.d n (n+1)).hom ((f.chainMap.f n).hom x)=0
  rw [f.comm_value,hx.2,map_zero]

 theorem preserves_stableBoundaries (f : Map C D) (a n : ℤ) (x : C.complex.X n)
    (hx : x ∈ C.stableBoundaries a n) : (f.chainMap.f n).hom x ∈ D.stableBoundaries a n := by
  obtain ⟨z,hz,b,⟨y,rfl⟩,h⟩ := Submodule.mem_sup.mp hx
  rw [← h,map_add]
  apply Submodule.add_mem
  · exact Submodule.mem_sup_left (f.weight_preserves n (a-1) ⟨z,hz,rfl⟩)
  · rw [← f.comm_value]
    exact Submodule.mem_sup_right ⟨_,rfl⟩

 def stablePageMap (f : Map C D) (a n : ℤ) : C.StablePage a n →ₗ[K] D.StablePage a n :=
  gradedMap _ _ _ _ (f.chainMap.f n).hom (f.preserves_stableCycles a n) (f.preserves_stableBoundaries a n)

 theorem stablePageGradedHomologyEquiv_natural (f : Map C D) (a n : ℤ) :
    (D.stablePageGradedHomologyEquiv a n).toLinearMap.comp (f.stablePageMap a n)=
      (f.cohomologyGradedMap a n).comp (C.stablePageGradedHomologyEquiv a n).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.stableCycles a n) (C.stableBoundaries a n)).mkQ_surjective x
  change gradedClass ((D.cohomologyWeight n).step a) ((D.cohomologyWeight n).step (a-1)) ⟨_,_⟩=
    gradedClass ((D.cohomologyWeight n).step a) ((D.cohomologyWeight n).step (a-1)) ⟨_,_⟩
  apply congrArg (gradedClass _ _)
  apply Subtype.ext
  exact (congrArg (fun f => f (⟨v.val,v.property.2⟩ : C.cochainCycles n))
    (f.cohomologyLinear_projection n)).symm

end CodexAIGC.MixedHodge.WeightedCochainComplex.Map