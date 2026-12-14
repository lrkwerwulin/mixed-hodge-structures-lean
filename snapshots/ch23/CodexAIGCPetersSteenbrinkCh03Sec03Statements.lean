import CodexAIGCNativeGeneralSheafMixedHodgeMorphisms
import CodexAIGCNativeGodementSectionsBoundedFunctor
import CodexAIGCPetersSteenbrinkCh03Sec03GodementStatements
import CodexAIGCPetersSteenbrinkCh03Sec03Normalization
import CodexAIGCPetersSteenbrinkCh03Sec03SheafTate
import CodexAIGCPetersSteenbrinkCh03Sec03SheafTensorCarriers
import CodexAIGCGeneralMixedLiteralTateFactory
import CodexAIGCGeneralMixedOriginalGradedFCohomology
import CodexAIGCGeneralMixedNativeGradedFDegeneration
import CodexAIGCGeneralMixedEOneStrictness
import CodexAIGCGeneralMixedHodgeComplexCategories
import CodexAIGCHodgeComplexWeakEquivalence
import CodexAIGCGeneralMixedCohomologyFunctor
import CodexAIGCNormalizedMixedTensor
import CodexAIGCPetersSteenbrinkCh03Sec03EulerStatements

/-!
# Peters–Steenbrink §3.3: Mixed Hodge Structures and Mixed Hodge Complexes
Book: printed pages 69–76; Definitions 3.13, 3.14, Remark 3.15,
Definition 3.16, Theorem 3.18, Lemma–Definition 3.19.

AUTHOR'S ERRATA: the base coefficient ring R is taken to be a Noetherian
subring of the REAL numbers (errata item 3, p. 62), rather than all of C.

Statement-only *source interface*, reusing genuine constructions, not adding
opaque stand-in Hodge complexes. A pending implication is explicitly `sorry`,
and is not presented as proved. The global derived-sections existence
assertion is stronger than a free-floating type without source compatibility.

The general-R mixed complex and sheaf complex data already exist in
CodexAIGCGeneralCoefficientMixedHodgeComplex and
CodexAIGCNativeGeneralSheafMixedHodgeComplex. Graded Hodge complexes,
the filtered comparison zigzags and their cohomological axioms are fields
of those source structures; they are not added as conclusions by fiat.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
open CodexAIGC.MixedHodge
open CategoryTheory Comparison
universe u

variable (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R]

/-- Definition 3.13(1): actual original-R mixed Hodge complexes,
including the two comparison pseudomorphisms, weight-graded HC conditions,
finite cohomology and native Hodge differential strictness. -/
abbrev Definition313MixedComplex := GeneralCoefficientMixedHodgeComplex R

/-- Definition 3.13(2): mixed Hodge complexes of sheaves on an arbitrary
topological space, with actual sheaf comparison pseudomorphisms and
weight-graded derived Hodge-complex conditions. -/
abbrev Definition313MixedSheafComplex (X : TopCat) :=
  NativeGeneralSheafMixedHodgeComplex R X

/-- The graded piece required by Definition 3.13(1) is the
genuine weight-graded field-coefficient Hodge complex. -/
def definition_3_13_weightGraded
    (H : Definition313MixedComplex R) (m : ℤ) :
    FieldCoefficientHodgeComplex (CanonicalRationalization.Carrier R) m :=
  H.weightGradedHodgeComplex m

/-- The corresponding sheaf graded piece from Definition 3.13(2). -/
def definition_3_13_sheafWeightGraded (X : TopCat)
    (H : Definition313MixedSheafComplex R X) (m : ℤ) :
    NativeFieldSheafHodgeComplex (CanonicalRationalization.Carrier R) X m :=
  H.weightGradedHodgeComplex m

/-- Definition 3.14: literal original-coefficient Tate tensor, including
the weight index shift by 2k and the Hodge index shift by k.
This is a real constructor, not a new independent axiom. -/
def definition_3_14_tateComplex
    (H : Definition313MixedComplex R) (k : ℤ) :
    Definition313MixedComplex R := H.literalTate k

/-- The shape predicate for a mixed Hodge complex already in normal form.
`MixedComparisonNormalization` gives the derived compatibility with an
arbitrary comparison zigzag. -/
def definition_3_15_isNormalized
    (H : Definition313MixedComplex R) : Prop :=
  H.firstComparison.shape = Comparison.Shape.backward Comparison.Shape.nil ∧
    H.secondComparison.shape = Comparison.Shape.backward Comparison.Shape.nil

/-- Definition 3.16(1): the actual triple of morphisms and diagrams of
comparison pseudomorphisms. -/
abbrev Definition316ComplexHom
    (H G : Definition313MixedComplex R) :=
  GeneralCoefficientMixedHodgeComplex.Hom H G

/-- Definition 3.16(2): the actual sheaf-level triple of morphisms
together with both componentwise comparison-zigzag coherences. -/
abbrev Definition316SheafHom (X : TopCat)
    (H G : Definition313MixedSheafComplex R X) :=
  NativeGeneralSheafMixedHodgeComplex.Hom H G

/-- Theorem 3.18(II)(i) on a realized non-sheaf global MHC:
the actual original-R cohomology is equipped with a mixed Hodge structure.
The passage back to sheaf hypercohomology uses the Godement isomorphism
and is kept distinct from the unproved realization theorem above. -/
def theorem_3_18_II_i_cohomology
    (G : Definition313MixedComplex R) (n : ℤ) :
    letI := G.cohomology_finite n
    CanonicalRationalization.MixedHodgeStructure R
      (G.source.complex.homology n) :=
  G.cohomologyMixed n

/-- Theorem 3.18(II)(i): weight on H^n is W_{m-n}, not W_m. -/
theorem theorem_3_18_II_i_weight (G : Definition313MixedComplex R)
    (n m : ℤ) :
    letI := G.cohomology_finite n
    (G.cohomologyMixed n).weight.step m =
      ((G.rationalized.weighted.cohomologyWeight n).step (m-n)).comap
        (G.rationalizedCohomologyEquiv n).toLinearMap :=
  G.cohomologyMixed_weight_step n m

/-- Theorem 3.18(II)(ii): E1(W) differentials are strict for F. -/
theorem theorem_3_18_II_ii_E1_strict (G : Definition313MixedComplex R)
    (a n p : ℤ) :
    ((G.native.bifiltered.pageDirectFiltration 1 a n).step p).map
        (G.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n) =
      (G.native.bifiltered.pageDirectFiltration 1 (a-1) (n+1)).step p ⊓
        LinearMap.range (G.native.bifiltered.toWeightedCochainComplex.spectralDifferential 1 a n) :=
  G.eOneDifferential_native_strict a n p

/-- Theorem 3.18(II)(iii): W-spectral sequence degenerates at E2. -/
theorem theorem_3_18_II_iii_W_E2 (G : Definition313MixedComplex R)
    (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    G.native.bifiltered.toWeightedCochainComplex.spectralDifferential r a n = 0 :=
  G.nativeHigherDifferential_eq_zero r hr a n

/-- Theorem 3.18(II)(iv): F-spectral sequence degenerates at E1. -/
theorem theorem_3_18_II_iv_F_E1 (G : Definition313MixedComplex R)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    G.native.bifiltered.filtrationSpectralComplex.spectralDifferential r a n = 0 :=
  G.nativeFSpectralDifferential_eq_zero r hr a n

/-- Theorem 3.18(II)(iv), graded-F cohomology comparison of actual spaces. -/
def theorem_3_18_II_iv_gradedFCohomology
    (G : Definition313MixedComplex R) (p n : ℤ) :
    letI := G.cohomology_finite n
    (G.native.bifiltered.gradedFiltrationComplex p).complex.homology n ≃ₗ[ℂ]
      GradedQuotient ((G.cohomologyMixed n).hodge.step p)
        ((G.cohomologyMixed n).hodge.step (p+1)) :=
  G.nativeGradedFiltrationOriginalCohomologyEquiv p n

/-- Theorem 3.18(II)(v): Gr_F of the W spectral sequence degenerates at E2. -/
theorem theorem_3_18_II_v_gradedF_W_E2 (G : Definition313MixedComplex R)
    (p : ℤ) (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    (G.native.bifiltered.gradedFiltrationComplex p).spectralDifferential r a n = 0 :=
  G.actualGradedFHigherDifferential_eq_zero p r hr a n


/-- Theorem 3.18(III) on actual global mixed Hodge complexes:
a morphism of three-layer data induces a morphism of original-R MHS
on cohomology. The sheaf-level assertion also requires part (I). -/
def theorem_3_18_III_cohomologyMorphism
    {G J : Definition313MixedComplex R}
    (f : Definition316ComplexHom R G J) (n : ℤ) :
    letI := G.cohomology_finite n
    letI := J.cohomology_finite n
    RationalizedCoefficientMixedHodgeMorphism
      (G.cohomologyMixed n) (J.cohomologyMixed n) :=
  f.cohomologyMixedMorphism n

/-- Lemma–Definition 3.19, weak equivalence of global MHCs:
the underlying original-R chain map is a quasi-isomorphism; it need
NOT be a bifiltered quasi-isomorphism. -/
def definition_3_19_weakEquivalence
    {G J : Definition313MixedComplex R}
    (f : Definition316ComplexHom R G J) : Prop :=
  (Comparison.BoundedCochain.quasiIso (ModuleCat R)) f.source

/-- Lemma–Definition 3.19: a weak equivalence yields an isomorphism
of the actual original-coefficient mixed Hodge structures. -/
theorem lemma_3_19_global_mixedIso
    {G J : Definition313MixedComplex R}
    (f : Definition316ComplexHom R G J)
    (hf : definition_3_19_weakEquivalence R f) (n : ℤ) :
    IsIso ((GeneralCoefficientMixedHodgeComplex.cohomologyMixedFunctor R n).map f) := by
  sorry

/-- Lemma 3.20(2), the *existing proven* tensor construction for normalized
rational mixed Hodge complexes. A tensor constructor for arbitrary
Noetherian original-R sheaf MHCs is not claimed by this specialization. -/
def lemma_3_20_2_tensor_rational
    (G J : NormalizedRationalMixedHodgeComplex.{0})
    (N M : ℤ) [G.filtered.complex.IsStrictlyGE N]
    [J.filtered.complex.IsStrictlyGE M] :
    NormalizedRationalMixedHodgeComplex.{0} :=
  G.tensor J N M

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
