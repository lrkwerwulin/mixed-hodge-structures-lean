import CodexAIGCPetersSteenbrinkCh03Sec03GodementStatements
import CodexAIGCFieldHodgeComplexCohomology
import CodexAIGCFieldMixedGrothendieckGroup
import CodexAIGCGeneralMixedOriginalCohomology
import CodexAIGCNativeGeneralSheafMixedHodgeMorphisms

/-!
# Peters–Steenbrink §3.3: Hodge–Grothendieck Euler and sheaf functoriality

This completes the *finite-cohomological-amplitude* algebraic formulation
of Theorem 3.18(II)(vi), p.74, and expresses the sheaf version of
3.18(III) as a compatibility with the actual source RΓ map.

This is statement-first, not a claim of the global Godement MHC factory.
Infinite-dimensional Euler sums are not defined, so the support condition
is not silently dropped.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge.NativeSheafCoefficients
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
open CodexAIGC.MixedHodge
universe u

variable (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R]
abbrev K := CanonicalRationalization.Carrier R

/-- The weight-graded cohomology carries the ACTUAL pure Hodge structure
induced by F, not just an assigned weight label. -/
def weightGradedHodgeObject
    (G : GeneralCoefficientMixedHodgeComplex R) (m n : ℤ) :
    CoefficientHodgeCat (K R) := by
  let H := G.weightGradedHodgeComplex m
  letI := H.cohomology_finite n
  exact {
    carrier := ModuleCat.of (K R) (H.source.complex.homology n)
    hodge := H.cohomologyHodge n }

/-- The total MHS cohomology H^n(G), rationalized over K, as an actual
object of the field-MHS abelian category. -/
def totalCohomFieldObject
    (G : GeneralCoefficientMixedHodgeComplex R) (n : ℤ) :
    FieldMixedHodgeCat (K R) := by
  letI := G.cohomology_finite n
  exact {
    carrier := ModuleCat.of (K R) ((K R) ⊗[R] G.source.complex.homology n)
    hodge := (G.cohomologyMixed n).fieldHodge }

/-- Definition (III–1): finite-support Hodge–Grothendieck characteristic
over the actual field coefficient pure Hodge K0. -/
def gradedHodgeEuler
    (G : GeneralCoefficientMixedHodgeComplex R)
    (support : Finset (ℤ × ℤ)) :
    CoefficientPureGrothendieckGroup (K R) :=
  ∑ a ∈ support, (if Even a.2 then (1 : ℤ) else -1) •
    CoefficientPureGrothendieckGroup.objectClass (K R)
      (weightGradedHodgeObject R G a.1 a.2)

/-- The right side of Theorem 3.18(II)(vi): alternating sum of the
pure-Hodge K0 classes of the genuine MHS on total cohomology. -/
def cohomologyHodgeEuler
    (G : GeneralCoefficientMixedHodgeComplex R)
    (support : Finset ℤ) :
    CoefficientPureGrothendieckGroup (K R) :=
  ∑ n ∈ support, (if Even n then (1 : ℤ) else -1) •
    FieldMixedHodgeCat.pureGrothendieckClass
      (totalCohomFieldObject R G n)

/-- Theorem 3.18(II)(vi), formula (III–11), in a scope where both
alternating sums are finite. The two support predicates refer to actual
weight-graded and original-R cohomology objects. -/
theorem theorem_3_18_II_vi_K0
    (G : GeneralCoefficientMixedHodgeComplex R)
    (gradedSupport : Finset (ℤ × ℤ)) (cohomSupport : Finset ℤ)
    (hW : ∀ m n, (m,n) ∉ gradedSupport →
      Subsingleton ((G.rationalized.graded m).complex.homology n))
    (hH : ∀ n, n ∉ cohomSupport → Subsingleton (G.source.complex.homology n)) :
    gradedHodgeEuler R G gradedSupport =
      cohomologyHodgeEuler R G cohomSupport := by
  sorry

/-- The full sheaf-hypercohomology MHS functor of Theorem 3.18(III)
must have original-R underlying maps equal to the genuine maps on
derived global sections, rather than arbitrary unrelated MHS morphisms. -/
structure SheafCohomologyMHSRealization (X : TopCat) where
  object : ∀ (G : NativeGeneralSheafMixedHodgeComplex R X) (n : ℤ),
    letI := G.cohomology_finite n
    CanonicalRationalization.MixedHodgeStructure R
      ((hypercohomologyComparisonFunctor X R n).obj G.source)
  object_comparison : ∀ (G : NativeGeneralSheafMixedHodgeComplex R X) (n : ℤ),
    let A := godementMixedHodgeComplex R X G
    letI := G.cohomology_finite n
    letI := A.cohomology_finite n
    let e := NativeModuleSheaves.nativeGodementHypercohomologyComputedIso R X G.source n
    ∃ u : RationalizedCoefficientMixedHodgeMorphism (object G n) (A.cohomologyMixed n),
      ∃ v : RationalizedCoefficientMixedHodgeMorphism (A.cohomologyMixed n) (object G n),
        u.linear = e.hom.hom ∧ v.linear = e.inv.hom
  map : ∀ (G J : NativeGeneralSheafMixedHodgeComplex R X)
    (f : G ⟶ J) (n : ℤ),
      letI := G.cohomology_finite n
      letI := J.cohomology_finite n
      RationalizedCoefficientMixedHodgeMorphism (object G n) (object J n)
  map_linear : ∀ (G J : NativeGeneralSheafMixedHodgeComplex R X)
    (f : G ⟶ J) (n : ℤ),
    letI := G.cohomology_finite n
    letI := J.cohomology_finite n
    (map G J f n).linear =
      ((NativeGeneralSheafMixedHodgeComplex.cohomologyFunctor
        (R:=R) (X:=X) n).map f).hom

/-- Theorem 3.18(III), general sheaf MHS functoriality; the proof
needs Theorem 3.18(I) and canonical Godement comparison coherences. -/
theorem theorem_3_18_III_sheaf (X : TopCat) :
    Nonempty (SheafCohomologyMHSRealization R X) := by
  sorry

/-- A weak equivalence is a quasi-isomorphism on the original-R sheaf
complexes. The filtration plays no role in this test. -/
def definition_3_19_sheafWeakEquivalence (X : TopCat)
    {H J : NativeGeneralSheafMixedHodgeComplex R X} (f : H ⟶ J) : Prop :=
  (CochainComplex.Plus.quasiIso (NativeModuleSheaves.ModuleSheaf R X)) f.source

/-- The ordinary hypercohomology functor inverts weak equivalences. -/
theorem lemma_3_19_sheafHypercohomologyIso (X : TopCat)
    {H J : NativeGeneralSheafMixedHodgeComplex R X}
    (f : H ⟶ J) (hf : definition_3_19_sheafWeakEquivalence R X f) (n : ℤ) :
    IsIso ((NativeGeneralSheafMixedHodgeComplex.cohomologyFunctor (R:=R) (X:=X) n).map f) :=
  hypercohomologyComparisonFunctor_inverts X R n _ hf

/-- Lemma–Definition 3.19, with the inverse on the actual sheaf
hypercohomology MHS and its underlying original-R linear map. -/
theorem lemma_3_19_sheafMixedIso (X : TopCat) (A : SheafCohomologyMHSRealization R X)
    {H J : NativeGeneralSheafMixedHodgeComplex R X} (f : H ⟶ J)
    (hf : definition_3_19_sheafWeakEquivalence R X f) (n : ℤ) :
    letI := H.cohomology_finite n
    letI := J.cohomology_finite n
    letI := lemma_3_19_sheafHypercohomologyIso R X f hf n
    ∃ v : RationalizedCoefficientMixedHodgeMorphism (A.object J n) (A.object H n),
      v.linear = (inv ((NativeGeneralSheafMixedHodgeComplex.cohomologyFunctor
        (R := R) (X := X) n).map f)).hom := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
