import CodexAIGCRationalTateTensorCohomology
import CodexAIGCWeightedTateQuasiIso

/-! Prepared, unverified: literal rational Tate tensor weighted carrier,
with actual rank-one basis comparison to shifted weight data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory
variable {K : Type} [Field K] [Algebra ℚ K]

def weighted (C : WeightedCochainComplex K) (k : ℤ) : WeightedCochainComplex K where
  complex := complex K k C.complex
  weight i := ((C.weight i).shift (2*k)).comap (basisEquiv K k (C.complex.X i)).toLinearMap
    (basisEquiv K k (C.complex.X i)).injective
  weight_preserves := by
    intro i j a
    rintro y ⟨x,hx,rfl⟩
    change basisEquiv K k (C.complex.X j)
      ((moduleFunctor K k).map (C.complex.d i j) x) ∈ (C.weight j).step (a+2*k)
    rw [basisEquiv_naturality]
    exact C.weight_preserves i j (a+2*k) ⟨basisEquiv K k (C.complex.X i) x,hx,rfl⟩

def bounded (C : BoundedWeightedCochain K) (k : ℤ) : BoundedWeightedCochain K where
  weighted := weighted C.weighted k
  boundedBelow := by
    obtain ⟨N,hN⟩ := C.boundedBelow
    letI := hN
    refine ⟨N,?_⟩
    apply (weighted C.weighted k).complex.isStrictlyGE_iff N |>.mpr
    intro i hi
    letI : Subsingleton (C.weighted.complex.X i) :=
      ModuleCat.subsingleton_of_isZero (C.weighted.complex.isZero_of_isStrictlyGE N i hi)
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact Function.Injective.subsingleton (basisEquiv K k (C.weighted.complex.X i)).injective

def boundedBasisIso (C : BoundedWeightedCochain K) (k : ℤ) :
    bounded C k ≅ C.weightReindex (2*k) where
  hom := {
    chainMap := (basisChainIso K k C.weighted.complex).hom
    weight_preserves := by
      intro i a
      rintro y ⟨x,hx,rfl⟩
      exact hx }
  inv := {
    chainMap := (basisChainIso K k C.weighted.complex).inv
    weight_preserves := by
      intro i a
      rintro y ⟨x,hx,rfl⟩
      change basisEquiv K k (C.weighted.complex.X i)
        ((basisEquiv K k (C.weighted.complex.X i)).symm x) ∈ (C.weighted.weight i).step (a+2*k)
      change x ∈ (C.weighted.weight i).step (a+2*k) at hx
      simpa only [LinearEquiv.apply_symm_apply] using hx }
  hom_inv_id := by
    apply WeightedCochainComplex.Map.ext
    exact (basisChainIso K k C.weighted.complex).hom_inv_id
  inv_hom_id := by
    apply WeightedCochainComplex.Map.ext
    exact (basisChainIso K k C.weighted.complex).inv_hom_id

end CodexAIGC.MixedHodge.RationalTateTensor