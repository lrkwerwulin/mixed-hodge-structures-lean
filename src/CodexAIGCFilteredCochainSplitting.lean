import CodexAIGCFilteredSections
import CodexAIGCBifilteredComplex
import CodexAIGCGenericSpectralConvergence
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def DifferentialStrict : Prop := ∀ n p : ℤ,
  CodexAIGC.FilteredLinearMap.Strict (C.complex.d n (n+1)).hom
    ((C.filtration n).step p) ((C.filtration (n+1)).step p)

def boundaryFiltration (n : ℤ) :
    DecreasingFiltration K (LinearMap.range (C.complex.d n (n+1)).hom) :=
  (C.filtration (n+1)).restrict _

theorem rangeRestrictedDifferential_strict (hd : C.DifferentialStrict) (n p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (C.complex.d n (n+1)).hom.rangeRestrict
      ((C.filtration n).step p) ((C.boundaryFiltration n).step p) := by
  apply (CodexAIGC.FilteredLinearMap.strict_iff_preserves_and_lift _ _ _).mpr
  constructor
  · intro x hx
    exact (hd n p).preserves hx
  · intro y _ hy
    obtain ⟨x,hx,he⟩ := (hd n p).lift y.property hy
    exact ⟨x,hx,Subtype.ext he⟩

def boundarySection (hd : C.DifferentialStrict) (n : ℤ) :
    LinearMap.range (C.complex.d n (n+1)).hom →ₗ[K] C.complex.X n :=
  DecreasingFiltration.filteredSection (C.filtration n) (C.boundaryFiltration n)
    (C.complex.d n (n+1)).hom.rangeRestrict
    (LinearMap.range_eq_top.mp (C.complex.d n (n+1)).hom.range_rangeRestrict)
    (C.rangeRestrictedDifferential_strict hd n)

theorem boundarySection_rightInverse (hd : C.DifferentialStrict) (n : ℤ) :
    (C.complex.d n (n+1)).hom.rangeRestrict.comp (C.boundarySection hd n)=LinearMap.id :=
  DecreasingFiltration.filteredSection_rightInverse _ _ _ _ _

theorem boundarySection_preserves (hd : C.DifferentialStrict) (n p : ℤ) :
    ((C.boundaryFiltration n).step p).map (C.boundarySection hd n) ≤
      (C.filtration n).step p :=
  DecreasingFiltration.filteredSection_preserves _ _ _ _ _ p

def cycleProjection (hd : C.DifferentialStrict) (n : ℤ) :
    C.complex.X n →ₗ[K] C.toWeightedCochainComplex.cochainCycles n :=
  (LinearMap.id-(C.boundarySection hd n).comp
    (C.complex.d n (n+1)).hom.rangeRestrict).codRestrict _ (by
      intro x
      change (C.complex.d n (n+1)).hom
        (x-C.boundarySection hd n ((C.complex.d n (n+1)).hom.rangeRestrict x))=0
      rw [map_sub]
      have hh := congrArg Subtype.val (LinearMap.congr_fun
        (C.boundarySection_rightInverse hd n) ((C.complex.d n (n+1)).hom.rangeRestrict x))
      exact sub_eq_zero.mpr hh.symm)

@[simp] theorem cycleProjection_val (hd : C.DifferentialStrict) (n : ℤ) (x : C.complex.X n) :
    (C.cycleProjection hd n x).val=
      x-C.boundarySection hd n ((C.complex.d n (n+1)).hom.rangeRestrict x) := rfl

theorem cycleProjection_preserves (hd : C.DifferentialStrict) (n p : ℤ) :
    ((C.filtration n).step p).map (C.cycleProjection hd n) ≤
      (((C.filtration n).restrict (C.toWeightedCochainComplex.cochainCycles n)).step p) := by
  rintro y ⟨x,hx,rfl⟩
  change (C.cycleProjection hd n x).val ∈ (C.filtration n).step p
  rw [C.cycleProjection_val]
  apply Submodule.sub_mem _ hx
  apply C.boundarySection_preserves hd n p
  exact ⟨_,(hd n p).preserves hx,rfl⟩
end CodexAIGC.MixedHodge.BifilteredCochainComplex

