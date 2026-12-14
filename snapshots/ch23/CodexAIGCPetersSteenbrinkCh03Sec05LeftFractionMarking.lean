import CodexAIGCPetersSteenbrinkCh03RationalCoefficients
import CodexAIGCPetersSteenbrinkCh03Sec03Normalization
import CodexAIGCPetersSteenbrinkCh03Sec05TriangulatedMarking
import CodexAIGCGeneralMixedHodgeComplexCategories
import CodexAIGCFieldHodgeComplexCohomology
import CodexAIGCFieldPolarization

/-! The comparison model for 3.36 with arbitrary normalized left
fractions and with polarizability on the actual weight grades. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

open CategoryTheory CategoryTheory.Limits Pretriangulated Comparison Sec03_03

local notation "R" => rationalRealCoefficients
local notation "K" => CanonicalRationalization.Carrier rationalRealCoefficients

private def weightGradePure (G : GeneralCoefficientMixedHodgeComplex R) (a n : ℤ) :
    let H := G.weightGradedHodgeComplex a
    letI := H.cohomology_finite n
    FieldPureHodgeStructure K (H.source.complex.homology n) (a+n) := by
  let H := G.weightGradedHodgeComplex a
  letI := H.cohomology_finite n
  exact ⟨(H.cohomologyHodge n).hodge, by sorry⟩

/-- Actual normalized complexes as in (III–8), with strict morphisms
of both comparison diagrams and the polarizability needed for cones. -/
def normalizedLeftFractionProperty : ObjectProperty (GeneralCoefficientMixedHodgeComplex R) :=
  fun G =>
    G.firstComparison.shape = .backward .nil ∧
    G.secondComparison.shape = .backward .nil ∧
    (∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero (G.source.complex.homology n)) ∧
    (∀ a n : ℤ,
      letI := (G.weightGradedHodgeComplex a).cohomology_finite n
      Nonempty (FieldPolarization (weightGradePure G a n)))

abbrev PolarizableLeftFractionMHC := normalizedLeftFractionProperty.FullSubcategory

def leftFractionWeakEquivalence : MorphismProperty PolarizableLeftFractionMHC :=
  fun _ _ f => (BoundedCochain.quasiIso (ModuleCat R)) f.hom.source

abbrev boundedLeftFractionDerived := leftFractionWeakEquivalence.Localization

private def restrictRational (A : Type) [CommRing A] (e : A →+* ℚ) :=
  (ModuleCat.restrictScalars e).mapHomologicalComplex (.up ℤ)

/-- A presentation of the rational identity model as an actual pair of
left fractions. The three isomorphisms retain the cochains, the weight
and Hodge steps, and both coefficient comparison maps. -/
structure IdentityComparisonPresentation
    (A : BoundedPolarizableNormalizedMHC.{0}) (G : PolarizableLeftFractionMHC) where
  original : (restrictRational R rationalRealCoefficientsEquiv.symm.toRingHom).obj A.complex.filtered.complex ≅
    G.obj.source.complex
  rational : (restrictRational K rationalRealRationalizationEquiv.toRingHom).obj A.complex.filtered.complex ≅
    G.obj.rationalized.weighted.complex
  native : A.complex.filtered.complexifiedComplex ≅ G.obj.native.bifiltered.complex
  rational_weight : ∀ (n a : ℤ) (x : A.complex.filtered.complex.X n),
    x ∈ (A.complex.filtered.weight n).step a ↔
      rational.hom.f n x ∈ (G.obj.rationalized.weighted.weight n).step a
  native_weight : ∀ n a : ℤ,
    ((A.complex.filtered.toComplexBifiltered.weight n).step a).map (native.hom.f n).hom =
      (G.obj.native.bifiltered.weight n).step a
  native_hodge : ∀ n p : ℤ,
    ((A.complex.filtered.hodge n).step p).map (native.hom.f n).hom =
      (G.obj.native.bifiltered.filtration n).step p
  fractions : MixedComparisonNormalization G.obj
  first_denom_iso : IsIso fractions.alpha.denominator
  second_denom_iso : IsIso fractions.beta.denominator
  first_coefficient_map :
    letI := first_denom_iso
    let b := fractions.alpha.numerator ≫ inv fractions.alpha.denominator
    ∀ (n : ℤ) (x : A.complex.filtered.complex.X n), b.f n (original.hom.f n x) = rational.hom.f n x
  second_coefficient_map :
    letI := second_denom_iso
    let b := fractions.beta.numerator ≫ inv fractions.beta.denominator
    ∀ (n : ℤ) (x : A.complex.filtered.complex.X n),
      b.chainMap.f n (rational.hom.f n x) = native.hom.f n (1 ⊗ₜ[ℚ] x)

/-- The localized comparison is induced by a functor of the actual
normalized models, with the marking comparisons at each object. -/
structure LeftFractionMarkingBridge where
  expansion : BoundedPolarizableNormalizedMHC.{0} ⥤ PolarizableLeftFractionMHC
  presentation : ∀ A, IdentityComparisonPresentation A (expansion.obj A)
  localized : boundedNormalizedDerived.{0} ≌ boundedLeftFractionDerived
  compatibility : expansion ⋙ leftFractionWeakEquivalence.Q ≅
    targetWeakEquivalence.Q ⋙ localized.functor

theorem lemma_3_36_leftFractionBridge : Nonempty LeftFractionMarkingBridge := by
  sorry

/-- Transport of the actual cone triangulation through the comparison
of the localized models. Distinguished triangles in the left-fraction
model are exactly the images of the specified cone triangles up to iso. -/
structure LeftFractionTriangulation (T : NormalizedDerivedTriangulation.{0})
    (L : LeftFractionMarkingBridge) where
  additive : Preadditive boundedLeftFractionDerived
  zero : HasZeroObject boundedLeftFractionDerived
  shift : HasShift boundedLeftFractionDerived ℤ
  additive_shift :
    letI := additive
    letI := shift
    ∀ n : ℤ, (shiftFunctor boundedLeftFractionDerived n).Additive
  pretriangulated :
    letI := additive
    letI := zero
    letI := shift
    letI := additive_shift
    Pretriangulated boundedLeftFractionDerived
  triangulated :
    letI := additive
    letI := zero
    letI := shift
    letI := additive_shift
    letI := pretriangulated
    IsTriangulated boundedLeftFractionDerived
  commShift :
    letI := T.shift
    letI := shift
    L.localized.functor.CommShift ℤ
  distinguished_iff :
    letI := T.shift
    letI := shift
    letI := commShift
    ∀ Q : Triangle boundedLeftFractionDerived, Q ∈ pretriangulated.distinguishedTriangles ↔
      ∃ P : Triangle boundedNormalizedDerived.{0},
        P ∈ T.pretriangulated.distinguishedTriangles ∧
          Nonempty (Q ≅ L.localized.functor.mapTriangle.obj P)

/-- Lemma 3.36 reaches the full left-fraction derived category. The
triangulation is transported by the normalized model comparison. -/
theorem lemma_3_36_leftFractions :
    ∃ (M : BeilinsonTriangulatedMarking.{0}) (L : LeftFractionMarkingBridge),
      Nonempty (LeftFractionTriangulation M.target L) ∧
      Nonempty (boundedComplexToDerived.{0} ⋙ M.equivalence.functor ⋙ L.localized.functor ≅
        M.marking.functor ⋙ L.expansion ⋙ leftFractionWeakEquivalence.Q) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
