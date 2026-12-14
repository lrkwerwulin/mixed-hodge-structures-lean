import CodexAIGCNativeHypercohomologyShortExact
import CodexAIGCCanonicalTruncationHyperEpi

/-! The kernel of a normalized top-degree hypercohomology edge map is
the image of the preceding canonical truncation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.CanonicalTruncationKernel

open CategoryTheory CategoryTheory.Limits
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] (T : TopCat)

theorem image_eq_kernel (C : CochainComplex.Plus (ModuleSheaf R T)) (n : ℤ)
    {M : ModuleCat R} (e : hypercohomology R T C n ⟶ M)
    (α : hypercohomology R T
      (CanonicalGradedLowerBound.singleDegreePlus R T (C.obj.homology n) n) n ≅ M)
    (square : (hypercohomologyComparisonFunctor T R n).map
        (CanonicalTruncationHyperEpi.inclusion R T C n) ≫ e =
      (hypercohomologyComparisonFunctor T R n).map
        (CanonicalGradedLowerBound.canonicalStepToSingle R T C n) ≫ α.hom) :
    hypercohomologyImage C ((canonicalFiltered C).weight.step (n-1)) n =
      LinearMap.ker e.hom := by
  let W := (canonicalFiltered C).weight
  let A := CanonicalGradedLowerBound.canonicalStepPlus R T C (n-1)
  let B := CanonicalGradedLowerBound.canonicalStepPlus R T C n
  let D := weightedGradedPlus (canonicalFiltered C) n
  let i : A ⟶ B := ⟨W.gradedInclusion n⟩
  let g : B ⟶ D := ⟨W.gradedProjection n⟩
  let b := CanonicalTruncationHyperEpi.inclusion R T C n
  let a := CanonicalTruncationHyperEpi.inclusion R T C (n-1)
  let j := CanonicalGradedLowerBound.canonicalGradedToSingle R T C n
  let H := hypercohomologyComparisonFunctor T R n
  letI : Mono (W.gradedInclusion n) := by
    unfold Increasing.gradedInclusion
    infer_instance
  have hS : (ShortComplex.mk i.hom g.hom (W.gradedInclusion_projection n)).ShortExact :=
    CanonicalTruncationComparison.quotient_shortExact (W.gradedInclusion n)
  obtain ⟨hz, hS'⟩ := NativeHypercohomologyShortExact.exact R T i g
    (W.gradedInclusion_projection n) hS n
  have hx : Function.Exact (H.map i).hom (H.map g).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ShortComplex.mk (H.map i) (H.map g) hz)).mp hS'
  letI : IsIso (H.map j) :=
    CanonicalGradedLowerBound.canonicalGradedToSingle_hyperIso R T C n n
  haveI : Epi (H.map b) := CanonicalTruncationHyperEpi.epi R T C n
  have hb := (ModuleCat.epi_iff_surjective (H.map b)).mp inferInstance
  have ha : i ≫ b = a := by
    apply ObjectProperty.hom_ext
    exact Subobject.ofLE_arrow _
  have hq : g ≫ j = CanonicalGradedLowerBound.canonicalStepToSingle R T C n :=
    (Classical.choose_spec (CanonicalGradedLowerBound.exists_canonicalGradedToSingle R T C n)).1
  have se : H.map b ≫ e = H.map g ≫ (H.map j ≫ α.hom) := by
    rw [← Category.assoc, ← H.map_comp, hq]
    exact square
  let t := asIso (H.map j) ≪≫ α
  have hv (x : H.obj B) : e (H.map b x) = t.hom (H.map g x) :=
    ConcreteCategory.congr_hom se x
  have hu (x : H.obj A) : H.map b (H.map i x) = H.map a x :=
    ConcreteCategory.congr_hom ((H.map_comp i b).symm.trans (congrArg H.map ha)) x
  ext y
  change y ∈ LinearMap.range (H.map a).hom ↔ y ∈ LinearMap.ker e.hom
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    change e (H.map a x) = 0
    rw [← hu, hv]
    have h0 : H.map g (H.map i x) = 0 := (hx (H.map i x)).2 ⟨x, rfl⟩
    rw [h0, map_zero]
  · intro hy
    obtain ⟨x, rfl⟩ := hb y
    have h0 : H.map g x = 0 := by
      apply t.toLinearEquiv.injective
      change t.hom (H.map g x) = t.hom 0
      rw [← hv, map_zero]
      exact hy
    obtain ⟨z, hz⟩ := (hx x).1 h0
    refine ⟨z, ?_⟩
    change H.map a z = H.map b x
    rw [← hu]
    exact congrArg (H.map b) hz

end CodexAIGC.CanonicalTruncationKernel

#print axioms CodexAIGC.CanonicalTruncationKernel.image_eq_kernel
