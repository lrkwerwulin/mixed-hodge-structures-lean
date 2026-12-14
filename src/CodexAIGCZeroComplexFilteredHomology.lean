import CodexAIGCBifilteredHomologyMaps
import CodexAIGCCochainTensorFinite
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def cohomologyZeroBifiltered : BifilteredCochainComplex.{u} K where
  complex := C.cohomologyZeroComplex
  weight n := (C.cohomologyFiltration n).reverse
  weight_preserves := by intro i j a; change Submodule.map 0 _ ≤ _; simp
  filtration n := C.cohomologyFiltration n
  filtration_preserves := by intro i j p; change Submodule.map 0 _ ≤ _; simp

def zeroCycleSubtypeEquiv (h : ∀ i j, C.complex.d i j=0) (n : ℤ) :
    C.toWeightedCochainComplex.cochainCycles n ≃ₗ[K] C.complex.X n :=
  LinearEquiv.ofBijective (C.toWeightedCochainComplex.cochainCycles n).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,by
      change (C.complex.d n (n+1)).hom x=0
      rw [h]; rfl⟩,rfl⟩⟩

def zeroCohomologyProjectionEquiv (h : ∀ i j, C.complex.d i j=0) (n : ℤ) :
    C.toWeightedCochainComplex.cochainCycles n ≃ₗ[K] C.complex.homology n :=
  LinearEquiv.ofBijective (C.toWeightedCochainComplex.cohomologyProjection n) ⟨by
    intro x y hxy
    have hh := (C.toWeightedCochainComplex.cohomologyProjection_eq_iff n x y).mp hxy
    have hz : C.toWeightedCochainComplex.cochainIncoming n=0 := by
      ext z
      change (C.complex.d (n-1) n).hom z=0
      rw [h]; rfl
    rw [hz,LinearMap.range_zero] at hh
    exact sub_eq_zero.mp hh,
    C.toWeightedCochainComplex.cohomologyProjection_surjective n⟩

def zeroFilteredHomologyEquiv (h : ∀ i j, C.complex.d i j=0) (n : ℤ) :
    C.complex.homology n ≃ₗ[K] C.complex.X n :=
  (C.zeroCohomologyProjectionEquiv h n).symm.trans (C.zeroCycleSubtypeEquiv h n)

@[simp] theorem zeroFilteredHomologyEquiv_projection (h : ∀ i j, C.complex.d i j=0)
    (n : ℤ) (x : C.toWeightedCochainComplex.cochainCycles n) :
    C.zeroFilteredHomologyEquiv h n (C.toWeightedCochainComplex.cohomologyProjection n x)=x.val := by
  change C.zeroCycleSubtypeEquiv h n
    ((C.zeroCohomologyProjectionEquiv h n).symm (C.zeroCohomologyProjectionEquiv h n x))=x.val
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem zeroFilteredHomologyEquiv_filtration (h : ∀ i j, C.complex.d i j=0) (n p : ℤ) :
    ((C.cohomologyFiltration n).step p).map (C.zeroFilteredHomologyEquiv h n).toLinearMap=
      (C.filtration n).step p := by
  apply le_antisymm
  · rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
    change C.zeroFilteredHomologyEquiv h n
      (C.toWeightedCochainComplex.cohomologyProjection n x) ∈ (C.filtration n).step p
    rw [C.zeroFilteredHomologyEquiv_projection h n x]
    exact hx
  · intro y hy
    let x : C.toWeightedCochainComplex.cochainCycles n := ⟨y,by
      change (C.complex.d n (n+1)).hom y=0
      rw [h]; rfl⟩
    exact ⟨_,⟨x,hy,rfl⟩,C.zeroFilteredHomologyEquiv_projection h n x⟩
end CodexAIGC.MixedHodge.BifilteredCochainComplex

