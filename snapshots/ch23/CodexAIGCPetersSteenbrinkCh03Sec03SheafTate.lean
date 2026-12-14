import CodexAIGCNativeGeneralSheafMixedHodgeComplex
import CodexAIGCNativeSheafTateFiltrationShift
import CodexAIGCNativeSheafRationalTateTensor
import CodexAIGCNativeSheafTateBoundedFunctor
import CodexAIGCNativeSheafTatePeriod
import CodexAIGCNativeSheafFilteredMorphismData
import Mathlib.Algebra.Algebra.Rat
import CodexAIGCNativeSheafWeightedMapLift

/-! Definition 3.14 for sheaves, using the literal integral and rational
Tate tensor functors and the period on the complex comparison. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData

section Weighted

variable {S : Type} [CommRing S] {X : TopCat}

private def reindexWeight (s : ℤ) : BoundedFiltered S X ⥤ BoundedFiltered S X where
  obj C := ⟨C.complex, C.boundedBelow, C.weight.shift s⟩
  map f := ⟨f.chainMap, fun a => f.weightMap (a+s), fun a => f.comm (a+s)⟩
  map_id _ := WeightedMap.ext rfl
  map_comp _ _ := WeightedMap.ext rfl

private theorem reindexWeight_quasiIso (s : ℤ) {C D : BoundedFiltered S X}
    (f : C ⟶ D) (hf : FilteredQuasiIso S X f) :
    FilteredQuasiIso S X ((reindexWeight s).map f) := by
  sorry

end Weighted

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R] {X : TopCat}

local notation "K" => CanonicalRationalization.Carrier R

local instance : CharZero K where
  cast_injective m n h := by
    apply Nat.cast_injective (R := ℝ)
    simpa only [map_natCast] using congrArg (CanonicalRationalization.realMap R) h

private def rationalTateBasis (C : BoundedFiltered K X) (k : ℤ) :=
  NativeSheafRationalTate.basisComplexIso K X k C.complex

/-- On the rational tensor, the weight subcomplexes are the pullbacks of
the old W_{a+2k} along the actual rank-one lattice basis isomorphism. -/
def sheafRationalTate (C : BoundedFiltered K X) (k : ℤ) : BoundedFiltered K X where
  complex := (NativeSheafRationalTate.complexFunctor K X k).obj C.complex
  boundedBelow := by sorry
  weight := {
    step := fun a => (Subobject.map (rationalTateBasis C k).inv).obj (C.weight.step (a+2*k))
    monotone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

private def sheafRationalTateWeightedBasis (C : BoundedFiltered K X) (k : ℤ) :
    sheafRationalTate C k ⟶ (reindexWeight (2*k)).obj C :=
  WeightedMap.ofFactors (rationalTateBasis C k).hom (by intro a; sorry)

def sheafTateFirstComparison (H : NativeGeneralSheafMixedHodgeComplex R X) (k : ℤ) :
    SourceLinearSheafComparison X (algebraMap R K)
      ((NativeSheafIntegerTate.boundedComplexFunctor R X k).obj H.source)
      (sheafRationalTate H.rationalized k).toPlus := by
  let p := H.firstComparison
  let e := NativeSheafIntegerTate.boundedBasisIso R X k H.source
  let g : restrictPlus X (algebraMap R K) (sheafRationalTate H.rationalized k).toPlus ≅
      restrictPlus X (algebraMap R K) H.rationalized.toPlus :=
    ObjectProperty.isoMk _ ((restrictComplex X (algebraMap R K)).mapIso
      (rationalTateBasis H.rationalized k))
  let q : SourceLinearSheafComparison X (algebraMap R K)
      ((NativeSheafIntegerTate.boundedComplexFunctor R X k).obj H.source)
      H.rationalized.toPlus := ⟨p.intermediate, e.hom ≫ p.first, p.shape, p.tail⟩
  exact q.postcompose g.inv (by
    change QuasiIso g.inv.hom
    infer_instance)

private def weightedPeriod (D : BoundedFiltered ℂ X) (k : ℤ) : D ⟶ D where
  chainMap := (NativeSheafTatePeriod.complexIso X D.complex k).hom
  weightMap a := (NativeSheafTatePeriod.complexIso X (D.weight.step a : Complex ℂ X) k).hom
  comm := by sorry

/-- Reindex the entire weighted comparison zigzag, precompose the
rational lattice basis, and append the literal complex period. -/
def sheafTateSecondComparison (H : NativeGeneralSheafMixedHodgeComplex R X) (k : ℤ) :
    SourceLinearWeightedSheafComparison (algebraMap K ℂ)
      (sheafRationalTate H.rationalized k) (H.native.tateReindex k).weightFrontend := by
  let p := H.secondComparison.map (reindexWeight (2*k)) (reindexWeight_quasiIso (2*k))
  let e := sheafRationalTateWeightedBasis H.rationalized k
  let D := (H.native.tateReindex k).weightFrontend
  let q : SourceLinearWeightedSheafComparison (algebraMap K ℂ)
      (sheafRationalTate H.rationalized k) D :=
    ⟨p.intermediate, e ≫ p.first, p.shape, p.tail⟩
  exact q.postcompose ((weightedPeriod D k).restrictCoefficients (algebraMap K ℂ)) (by sorry)

/-- Definition 3.14 for a mixed Hodge complex of sheaves. -/
def definition_3_14_tateSheafComplex (H : NativeGeneralSheafMixedHodgeComplex R X) (k : ℤ) :
    NativeGeneralSheafMixedHodgeComplex R X where
  source := (NativeSheafIntegerTate.boundedComplexFunctor R X k).obj H.source
  cohomology_finite n := by
    letI := H.cohomology_finite n
    exact Module.Finite.equiv (((hypercohomologyComparisonFunctor X R n).mapIso
      (NativeSheafIntegerTate.boundedBasisIso R X k H.source)).symm.toLinearEquiv)
  rationalized := sheafRationalTate H.rationalized k
  native := H.native.tateReindex k
  firstComparison := sheafTateFirstComparison H k
  firstComparison_sheaf_iso := by sorry
  secondComparison := sheafTateSecondComparison H k
  secondComparison_graded_sheaf_iso := by sorry
  graded_comparison_induced_structure := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
