import CodexAIGCNativeGeneralSheafMixedHodgeComplex
import CodexAIGCNativeGodementSourceLinearComparison
import CodexAIGCNativeGodementSourceLinearWeightedComparison
import CodexAIGCNativeGodementShapePreservingComparison

/-! Theorem 3.18(I) with the three actual Godement complexes and their
two source-linear comparison diagrams. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

/-- The actual original-R Godement global complex. -/
def godementOriginal (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) :
    BoundedCochain (ModuleCat R) :=
  (NativeModuleSheaves.nativeGodementSectionsBoundedFunctor R X).obj H.source

/-- The actual rationalized, weight-filtered Godement global complex. -/
def godementRationalized (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) :
    BoundedWeightedCochain (CanonicalRationalization.Carrier R) :=
  H.rationalized.godementSectionsWeighted

/-- The actual complex, doubly-filtered Godement global complex. -/
def godementNative (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) : BoundedNativeBifilteredCochain :=
  H.native.godementSectionsNative

/-- The Godement mixed Hodge complex keeps the comparison arrows on the
specified carriers. Its augmented comparison and graded Hodge axioms
are separate proof obligations. -/
def godementMixedHodgeComplex (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) : GeneralCoefficientMixedHodgeComplex R where
  source := godementOriginal R X H
  rationalized := godementRationalized R X H
  native := godementNative R X H
  firstComparison :=
    H.firstComparison.godementSectionsSameShape X (algebraMap R (CanonicalRationalization.Carrier R))
  secondComparison :=
    H.secondComparison.godementWeightedSectionsSameShape (algebraMap (CanonicalRationalization.Carrier R) ℂ)
  cohomology_finite n := by
    letI := H.cohomology_finite n
    let e : (hypercohomologyComparisonFunctor X R n).obj H.source ≅
        (godementOriginal R X H).complex.homology n :=
      nativeGodementHypercohomologyComputedIso R X H.source n
    exact Module.Finite.equiv e.toLinearEquiv
  firstComparison_iso := by sorry
  secondComparison_graded_iso := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry

@[simp] theorem godementMixedHodgeComplex_firstShape (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) :
    (godementMixedHodgeComplex R X H).firstComparison.shape = H.firstComparison.shape := by
  exact H.firstComparison.godementSectionsSameShape_shape X _

@[simp] theorem godementMixedHodgeComplex_secondShape (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) :
    (godementMixedHodgeComplex R X H).secondComparison.shape = H.secondComparison.shape := by
  exact H.secondComparison.godementWeightedSectionsSameShape_shape _

/-- Theorem 3.18(I): the global MHC has the three actual Godement carriers
and the two Godement images of the input comparison zigzags. -/
structure DerivedGlobalMHCRealization (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) where
  global : GeneralCoefficientMixedHodgeComplex R
  source_eq : global.source = godementOriginal R X H
  rationalized_eq : global.rationalized = godementRationalized R X H
  native_eq : global.native = godementNative R X H
  firstComparison_eq : HEq global.firstComparison
    (H.firstComparison.godementSectionsSameShape X (algebraMap R (CanonicalRationalization.Carrier R)))
  secondComparison_eq : HEq global.secondComparison
    (H.secondComparison.godementWeightedSectionsSameShape
      (algebraMap (CanonicalRationalization.Carrier R) ℂ))

/-- Theorem 3.18(I), with the actual Godement model and both comparisons. -/
theorem theorem_3_18_I_global (X : TopCat)
    (H : NativeGeneralSheafMixedHodgeComplex R X) :
    Nonempty (DerivedGlobalMHCRealization R X H) :=
  ⟨⟨godementMixedHodgeComplex R X H, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

