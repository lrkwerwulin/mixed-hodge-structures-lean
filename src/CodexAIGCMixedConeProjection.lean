import CodexAIGCNormalizedMixedShift
import CodexAIGCMixedConeSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
open CochainComplex.HomComplex
namespace FilteredRationalCochainComplex
variable {K L : FilteredRationalCochainComplex.{u}}

/-- Mathlib's signed triangle projection is the negative first cone coordinate. -/
theorem mixedConeProjection_component (f : K.complex ⟶ L.complex) (i : ℤ) :
    ((CochainComplex.mappingCone.triangle f).mor₃.f i).hom =
      -(homotopyCofiber.fstX f i (i+1) rfl).hom := by
  have hc : (CochainComplex.mappingCone.triangle f).mor₃.f i =
      -homotopyCofiber.fstX f i (i+1) rfl := by
    apply CochainComplex.mappingCone.ext_from f (i+1) i (by omega)
    · have ht := CochainComplex.mappingCone.inl_v_triangle_mor₃_f f (i+1) i (by omega)
      simpa [CochainComplex.mappingCone.inl,CochainComplex.shiftFunctorObjXIso] using! ht
    · have ht := CochainComplex.mappingCone.inr_f_triangle_mor₃_f f i
      simpa [CochainComplex.mappingCone.inr,homotopyCofiber.inr] using! ht
  exact congrArg ModuleCat.Hom.hom hc
theorem mixedConeProjection_complex_apply (f : K.complex ⟶ L.complex) (i : ℤ)
    (x : Carrier ((CochainComplex.mappingCone f).X i)) :
    (((CochainComplex.mappingCone.triangle f).mor₃.f i).hom.baseChange ℂ) x =
      -(coneComplexCoordinates f i x).1 := by
  induction x using TensorProduct.induction_on with
  | zero => erw [map_zero]; simp
  | tmul z x =>
    erw [mixedConeProjection_component,LinearMap.baseChange_tmul]
    rw [coneComplexCoordinates_tmul,coneCoordinates_fst_apply]
    erw [LinearMap.neg_apply,TensorProduct.tmul_neg]
    rfl
  | add x y hx hy => simp only [map_add,Prod.fst_add,hx,hy,neg_add]

/-- Actual canonical cone projection to the actual normalized mixed shift. -/
def mixedConeProjection (f : Map K L) : Map (mixedCone f) K.mixedShiftOne where
  chainMap := (CochainComplex.mappingCone.triangle f.chainMap).mor₃
  weight_preserves := by
    intro i m
    rintro z ⟨x,hx,rfl⟩
    change (((CochainComplex.mappingCone.triangle f.chainMap).mor₃.f i).hom x) ∈
      (K.weight (i+1)).step (m-1)
    erw [mixedConeProjection_component,LinearMap.neg_apply]
    erw [← coneCoordinates_fst_apply]
    exact Submodule.neg_mem _ hx.1
  hodge_preserves := by
    intro i p
    rintro z ⟨x,hx,rfl⟩
    change (((CochainComplex.mappingCone.triangle f.chainMap).mor₃.f i).hom.baseChange ℂ x) ∈
      (K.hodge (i+1)).step p
    erw [mixedConeProjection_complex_apply]
    exact Submodule.neg_mem _ hx.1

end FilteredRationalCochainComplex
namespace NormalizedRationalMixedHodgeComplex

/-- The actual triangle projection induces a genuine MHS morphism on mathlib homology. -/
def mixedConeCohomologyProjection (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    MixedHodgeMorphism ((H.mixedCone J f).cohomologyMixed n) (H.mixedShiftOne.cohomologyMixed n) :=
  (H.mixedCone J f).cohomologyMixedMorphism (J := H.mixedShiftOne)
    (FilteredRationalCochainComplex.mixedConeProjection f) n

/-- The two actual cohomology MHS arrows are exact at the cone cohomology,
with genuine equality of rational range and kernel. -/
theorem mixedConeCohomology_exact_middle (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    LinearMap.range (H.mixedConeCohomologyInclusion J f n).linear =
      LinearMap.ker (H.mixedConeCohomologyProjection J f n).linear := by
  change LinearMap.range ((FilteredRationalCochainComplex.mixedConeInclusion f).cohomologyLinear n) =
    LinearMap.ker ((FilteredRationalCochainComplex.mixedConeProjection f).cohomologyLinear n)
  rw [FilteredRationalCochainComplex.Map.cohomologyLinear_eq_homologyMap,
    FilteredRationalCochainComplex.Map.cohomologyLinear_eq_homologyMap]
  have h := FilteredRationalCochainComplex.mixedConeHomology_exact_middle f n
  exact ((FilteredRationalCochainComplex.mixedConeShortComplex f).map
    (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n)).moduleCat_exact_iff_range_eq_ker.mp h
end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge



