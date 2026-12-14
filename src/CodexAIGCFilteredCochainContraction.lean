import CodexAIGCFilteredCohomologySplitting
import Mathlib.Algebra.Homology.Homotopy
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def boundarySectionBetween (hd : C.DifferentialStrict) (i j : ℤ) (hij : i+1=j) :
    LinearMap.range (C.complex.d i j).hom →ₗ[K] C.complex.X i := by
  subst j
  exact C.boundarySection hd i

theorem boundarySectionBetween_rightInverse (hd : C.DifferentialStrict)
    (i j : ℤ) (hij : i+1=j) :
    (C.complex.d i j).hom.rangeRestrict.comp (C.boundarySectionBetween hd i j hij)=LinearMap.id := by
  subst j
  exact C.boundarySection_rightInverse hd i

theorem boundarySectionBetween_preserves (hd : C.DifferentialStrict)
    (i j p : ℤ) (hij : i+1=j) :
    (((C.filtration j).restrict (LinearMap.range (C.complex.d i j).hom)).step p).map
      (C.boundarySectionBetween hd i j hij) ≤ (C.filtration i).step p := by
  subst j
  exact C.boundarySection_preserves hd i p

def cycleBoundaryResidual (n : ℤ) :
    C.toWeightedCochainComplex.cochainCycles n →ₗ[K]
      LinearMap.range (C.complex.d (n-1) n).hom :=
  ((C.toWeightedCochainComplex.cochainCycles n).subtype-
    (C.cohomologyInclusion n).comp (C.toWeightedCochainComplex.cohomologyProjection n)).codRestrict _ (by
      intro x
      have he : C.toWeightedCochainComplex.cohomologyProjection n x=
          C.toWeightedCochainComplex.cohomologyProjection n
            (C.cohomologySection n (C.toWeightedCochainComplex.cohomologyProjection n x)) :=
        (LinearMap.congr_fun (C.cohomologySection_rightInverse n) _).symm
      obtain ⟨y,hy⟩ := (C.toWeightedCochainComplex.cohomologyProjection_eq_iff n _ _).mp he
      exact ⟨y,congrArg Subtype.val hy⟩)

@[simp] theorem cycleBoundaryResidual_val (n : ℤ)
    (x : C.toWeightedCochainComplex.cochainCycles n) :
    (C.cycleBoundaryResidual n x).val=x.val-
      C.cohomologyInclusion n (C.toWeightedCochainComplex.cohomologyProjection n x) := rfl

theorem cycleBoundaryResidual_preserves (n p : ℤ) :
    ((C.cycleFiltration n).step p).map (C.cycleBoundaryResidual n) ≤
      (((C.filtration n).restrict (LinearMap.range (C.complex.d (n-1) n).hom)).step p) := by
  rintro y ⟨x,hx,rfl⟩
  change (C.cycleBoundaryResidual n x).val ∈ (C.filtration n).step p
  rw [C.cycleBoundaryResidual_val]
  apply Submodule.sub_mem _ hx
  apply C.cohomologyInclusion_preserves n p
  exact ⟨_,⟨x,hx,rfl⟩,rfl⟩

def contraction (hd : C.DifferentialStrict) (n : ℤ) :
    C.complex.X n →ₗ[K] C.complex.X (n-1) :=
  (C.boundarySectionBetween hd (n-1) n (by omega)).comp
    ((C.cycleBoundaryResidual n).comp (C.cycleProjection hd n))

theorem contraction_preserves (hd : C.DifferentialStrict) (n p : ℤ) :
    ((C.filtration n).step p).map (C.contraction hd n) ≤ (C.filtration (n-1)).step p := by
  rintro y ⟨x,hx,rfl⟩
  apply C.boundarySectionBetween_preserves hd (n-1) n p (by omega)
  refine ⟨_,?_,rfl⟩
  apply C.cycleBoundaryResidual_preserves n p
  exact ⟨_,C.cycleProjection_preserves hd n p ⟨x,hx,rfl⟩,rfl⟩

theorem differential_contraction (hd : C.DifferentialStrict) (n : ℤ) :
    (C.complex.d (n-1) n).hom.comp (C.contraction hd n)=
      (C.toWeightedCochainComplex.cochainCycles n).subtype.comp (C.cycleProjection hd n)-
        (C.cohomologyInclusion n).comp (C.cohomologyRetraction hd n) := by
  ext x
  have hh := congrArg Subtype.val (LinearMap.congr_fun
    (C.boundarySectionBetween_rightInverse hd (n-1) n (by omega))
      (C.cycleBoundaryResidual n (C.cycleProjection hd n x)))
  exact hh
def incomingCycleBetween (i j : ℤ) : C.complex.X i →ₗ[K]
    C.toWeightedCochainComplex.cochainCycles j :=
  (C.complex.d i j).hom.codRestrict _ (fun x => by
    exact congrArg (fun t : C.complex.X i ⟶ C.complex.X (j+1) => t.hom x)
      (C.complex.d_comp_d i j (j+1)))

theorem cohomologyProjection_incoming (i j : ℤ) (hij : i+1=j) (x : C.complex.X i) :
    C.toWeightedCochainComplex.cohomologyProjection j (C.incomingCycleBetween i j x)=0 := by
  have hi : i=j-1 := by omega
  subst i
  have hh := (C.toWeightedCochainComplex.cohomologyProjection_eq_iff j
    (C.incomingCycleBetween (j-1) j x) 0).mpr
      (show C.incomingCycleBetween (j-1) j x-0 ∈
        LinearMap.range (C.toWeightedCochainComplex.cochainIncoming j) from
          ⟨x,by simp only [sub_zero]; rfl⟩)
  simpa only [map_zero] using hh

def cycleBoundaryResidualBetween (i j : ℤ) (hij : i+1=j) :
    C.toWeightedCochainComplex.cochainCycles j →ₗ[K] LinearMap.range (C.complex.d i j).hom :=
  ((C.toWeightedCochainComplex.cochainCycles j).subtype-
    (C.cohomologyInclusion j).comp (C.toWeightedCochainComplex.cohomologyProjection j)).codRestrict _ (by
      intro x
      have hi : i=j-1 := by omega
      subst i
      have he : C.toWeightedCochainComplex.cohomologyProjection j x=
          C.toWeightedCochainComplex.cohomologyProjection j
            (C.cohomologySection j (C.toWeightedCochainComplex.cohomologyProjection j x)) :=
        (LinearMap.congr_fun (C.cohomologySection_rightInverse j) _).symm
      obtain ⟨y,hy⟩ := (C.toWeightedCochainComplex.cohomologyProjection_eq_iff j _ _).mp he
      exact ⟨y,congrArg Subtype.val hy⟩)

@[simp] theorem cycleBoundaryResidualBetween_val (i j : ℤ) (hij : i+1=j)
    (x : C.toWeightedCochainComplex.cochainCycles j) :
    (C.cycleBoundaryResidualBetween i j hij x).val=x.val-
      C.cohomologyInclusion j (C.toWeightedCochainComplex.cohomologyProjection j x) := rfl

def successorContraction (hd : C.DifferentialStrict) (n : ℤ) :
    C.complex.X (n+1) →ₗ[K] C.complex.X n :=
  (C.boundarySection hd n).comp ((C.cycleBoundaryResidualBetween n (n+1) rfl).comp
    (C.cycleProjection hd (n+1)))

theorem contraction_differential (hd : C.DifferentialStrict) (n : ℤ) (x : C.complex.X n) :
    C.successorContraction hd n ((C.complex.d n (n+1)).hom x)=
      C.boundarySection hd n ((C.complex.d n (n+1)).hom.rangeRestrict x) := by
  have hc : C.cycleProjection hd (n+1) ((C.complex.d n (n+1)).hom x)=
      C.incomingCycleBetween n (n+1) x :=
    C.cycleProjection_cycle hd (n+1) (C.incomingCycleBetween n (n+1) x)
  have hr : C.cycleBoundaryResidualBetween n (n+1) rfl (C.incomingCycleBetween n (n+1) x)=
      (C.complex.d n (n+1)).hom.rangeRestrict x := by
    apply Subtype.ext
    rw [C.cycleBoundaryResidualBetween_val,C.cohomologyProjection_incoming n (n+1) rfl x,
      map_zero,sub_zero]
    rfl
  change C.boundarySection hd n
    (C.cycleBoundaryResidualBetween n (n+1) rfl
      (C.cycleProjection hd (n+1) ((C.complex.d n (n+1)).hom x)))=_
  rw [hc,hr]
theorem contraction_identity (hd : C.DifferentialStrict) (n : ℤ) (x : C.complex.X n) :
    (C.complex.d (n-1) n).hom (C.contraction hd n x)+
      C.successorContraction hd n ((C.complex.d n (n+1)).hom x)+
      C.cohomologyInclusion n (C.cohomologyRetraction hd n x)=x := by
  have hh := LinearMap.congr_fun (C.differential_contraction hd n) x
  change (C.complex.d (n-1) n).hom (C.contraction hd n x) = (C.cycleProjection hd n x).val-
    C.cohomologyInclusion n (C.cohomologyRetraction hd n x) at hh
  rw [hh,C.contraction_differential,C.cycleProjection_val]
  abel
end CodexAIGC.MixedHodge.BifilteredCochainComplex







