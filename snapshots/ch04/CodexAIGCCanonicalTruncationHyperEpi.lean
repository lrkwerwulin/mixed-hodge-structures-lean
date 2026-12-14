import CodexAIGCCochainConeBounds
import CodexAIGCHypercohomologyCohomologicalBound
import CodexAIGCCanonicalGradedLowerBound
import CodexAIGCNativeHypercohomologySourceCone

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CanonicalTruncationHyperEpi
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] (X : TopCat)

def inclusion (C : CochainComplex.Plus (ModuleSheaf R X)) (m : ℤ) :
    CanonicalGradedLowerBound.canonicalStepPlus R X C m ⟶ C :=
  ObjectProperty.homMk ((canonicalFiltered C).weight.step m).arrow

theorem condition (C : CochainComplex.Plus (ModuleSheaf R X)) (m : ℤ) :
    SubcomplexOfDegreeSubobjects.CanonicalCondition C.obj m ((canonicalFiltered C).weight.step m) := by
  have he : (canonicalFiltered C).weight.step m = canonicalSubcomplex C.obj m :=
    Classical.choose_spec (exists_canonicalWeight C.obj) m
  exact he.symm ▸ Classical.choose_spec (exists_canonicalSubcomplex C.obj m)

theorem cone_isGE (C : CochainComplex.Plus (ModuleSheaf R X)) (m : ℤ) :
    (CochainComplex.mappingCone (inclusion R X C m).hom).IsGE (m+1) := by
  let K := (canonicalFiltered C).weight.step m
  let f := (inclusion R X C m).hom
  have hK := condition R X C m
  rw [CochainComplex.isGE_iff]
  intro n hn
  have hq : QuasiIsoAt f n :=
    CanonicalTruncationComparison.canonical_quasiIsoAt C.obj m K hK n (by omega)
  haveI : IsIso (homologyMap f n) := (quasiIsoAt_iff_isIso_homologyMap f n).mp hq
  haveI : Mono (homologyMap f (n+1)) := by
    by_cases hnm : n+1≤m
    · have hq' : QuasiIsoAt f (n+1) :=
        CanonicalTruncationComparison.canonical_quasiIsoAt C.obj m K hK (n+1) hnm
      haveI : IsIso (homologyMap f (n+1)) := (quasiIsoAt_iff_isIso_homologyMap f (n+1)).mp hq'
      infer_instance
    · have hz := CanonicalTruncationComparison.canonical_high_homology_zero C.obj m K hK (n+1) (by omega)
      exact hz.mono _
  exact ((CochainComplex.mappingCone f).exactAt_iff_isZero_homology n).mpr
    (CochainConeBounds.homology_zero f n)

theorem epi (C : CochainComplex.Plus (ModuleSheaf R X)) (m : ℤ) :
    Epi ((hypercohomologyComparisonFunctor X R m).map (inclusion R X C m)) := by
  let f := inclusion R X C m
  let D := nativeBoundedMappingCone R X f
  haveI : D.obj.IsGE (m+1) := cone_isGE R X C m
  have hz := HypercohomologyCohomologicalBound.isZero R X D (m+1) m (by omega)
  exact nativeHypercohomology_map_epi_of_cone_zero R X f m hz

end CodexAIGC.CanonicalTruncationHyperEpi
