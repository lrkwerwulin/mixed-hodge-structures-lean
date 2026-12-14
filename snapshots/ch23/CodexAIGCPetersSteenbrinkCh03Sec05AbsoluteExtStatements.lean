import CodexAIGCPetersSteenbrinkCh03Sec05AbsoluteStatements
import CodexAIGCPetersSteenbrinkCh03Sec05MarkingStatements
import CodexAIGCPetersSteenbrinkCh03Sec05ExtStatements
import CodexAIGCGeneralMixedCohomologyFunctor
import CodexAIGCFieldPolarization
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Peters–Steenbrink §3.5.2: absolute Hodge Ext and the hyper-Ext edges

The source's E2_{p,q} = Ext^p_MHS(R(0), H^q(K)) uses genuine
MHS-category Ext groups. The abutment uses the *actual*
H^(p+q)(Cone(delta)[-1]) in the normalized comparison tent.
The E2→E∞ two-column consequence (III–17) is a genuine short-exact
sequence statement, not a named dummy object.

As this is statement-first formalization, existence of the edge maps,
the comparison to derived Hom and exactness are explicit sorry obligations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
open CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits

variable (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R]

/-- The actual Tate unit R(0) is the rank-one original-R MHS with
concentrated weight zero and concentrated Hodge level zero. A chosen
basis avoids silently replacing integral lattices by rational ones. -/
structure TateZeroObject where
  object : MHSCat.{0} R
  basis : object.carrier ≃ₗ[R] R
  weight_zero : ∀ m : ℤ,
    object.hodge.weight.step m = if m < 0 then ⊥ else ⊤
  hodge_zero : ∀ p : ℤ,
    object.hodge.hodge.step p = if p ≤ 0 then ⊤ else ⊥

/-- The original rank-one Tate unit. This uses the original module R
and concentrated filtrations on its actual rationalization and complexification. -/
def canonicalTateZero : TateZeroObject R where
  object := {
    carrier := ModuleCat.of R R
    hodge := {
      fieldHodge := {
        weight := IncreasingFiltration.concentrated 0
        hodge := DecreasingFiltration.concentrated 0
        graded_pure := by sorry } } }
  basis := LinearEquiv.refl R R
  weight_zero := by sorry
  hodge_zero := by sorry

/-- The q-th genuine original-coefficient cohomology MHS of a mixed
Hodge complex, built by the already existing total-cohomology theory. -/
def hodgeCohomologyObject (H : GeneralCoefficientMixedHodgeComplex R) (q : ℤ) :
    MHSCat.{0} R :=
  GeneralCoefficientMixedHodgeComplex.cohomologyMixedObject R H q

private def weightGradedPure (H : GeneralCoefficientMixedHodgeComplex R) (a n : ℤ) :
    let G := H.weightGradedHodgeComplex a
    letI := G.cohomology_finite n
    FieldPureHodgeStructure (CanonicalRationalization.Carrier R) (G.source.complex.homology n) (a+n) := by
  let G := H.weightGradedHodgeComplex a
  letI := G.cohomology_finite n
  exact ⟨(G.cohomologyHodge n).hodge, by sorry⟩

def WeightGradedPolarizable (H : GeneralCoefficientMixedHodgeComplex R) : Prop :=
  ∀ a n : ℤ,
    letI := (H.weightGradedHodgeComplex a).cohomology_finite n
    Nonempty (FieldPolarization (weightGradedPure R H a n))

def HasBoundedMixedCohomology (H : GeneralCoefficientMixedHodgeComplex R) : Prop :=
  ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero (H.source.complex.homology n)

/-- The E2 page in p>=0 of the source's absolute-Hodge hyper-Ext
spectral sequence, in terms of actual Mathlib/GM Ext objects. -/
abbrev hyperExtE2 (U : TateZeroObject R)
    (H : GeneralCoefficientMixedHodgeComplex R) (p : ℕ) (q : ℤ) :=
  Abelian.Ext U.object (hodgeCohomologyObject R H q) p

/-- Vanishing of all columns p>=2 in the integral-or-field coefficient
scope of source Proposition 3.35, rather than assuming an arbitrary
coefficient-R category has cohomological dimension one. -/
theorem hyperExtE2_vanishes_high (hR : IntegralOrFieldCoeff R)
    (U : TateZeroObject R) (H : GeneralCoefficientMixedHodgeComplex R)
    (p : ℕ) (hp : 2 ≤ p) (q : ℤ) :
    Subsingleton (hyperExtE2 R U H p q) :=
  proposition_3_35 R hR U.object (hodgeCohomologyObject R H q) p hp

/-- Formula (III–17): the two edge maps in the actual cohomology
of the Beilinson comparison cone form a short exact sequence of
abelian groups, with target the real MHS Hom group. -/
structure AbsoluteHodgeHyperExtShortExact
    (U : TateZeroObject R) (H : GeneralCoefficientMixedHodgeComplex R)
    (T : NormalizedAbsoluteTent R H) (n : ℤ) where
  inclusion :
    hyperExtE2 R U H 1 (n-1) →+ NormalizedAbsoluteTent.absoluteHodgeCohomology R H T n
  projection :
    NormalizedAbsoluteTent.absoluteHodgeCohomology R H T n →+
      (U.object ⟶ hodgeCohomologyObject R H n)
  mono : Function.Injective inclusion
  exact : Function.Exact inclusion projection
  epi : Function.Surjective projection

/-- Source (III–17): for a mixed Hodge complex, the absolute Hodge
cohomology fits between Ext^1(R(0), H^(n-1)K) and Hom(R(0), H^n K).
The normalized comparison is chosen existentially, so the statement
does NOT assert the formula for arbitrary unrelated comparison arrows. -/
theorem theorem_III_17_absolute_hodge_SES (hR : IntegralOrFieldCoeff R)
    (U : TateZeroObject R)
    (H : GeneralCoefficientMixedHodgeComplex R)
    (hb : HasBoundedMixedCohomology R H) (hp : WeightGradedPolarizable R H) (n : ℤ) :
    ∃ T : NormalizedAbsoluteTent R H,
      Nonempty (AbsoluteHodgeHyperExtShortExact R U H T n) := by
  sorry

/-- The source's underlying cochain complex of rationalized-coefficient
MHSs is mapped to genuine original-R complexes, without forgetting
its original R modules or choosing rational splittings. -/
instance rationalizedMhsForget_preservesZero :
    (RationalizedMixedHodgeCat.forget R
      (CanonicalRationalization.Carrier R)
      (CanonicalRationalization.identification R)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

def underlyingOriginalRComplex (C : CochainComplex (MHSCat.{0} R) ℤ) :
    CochainComplex (ModuleCat R) ℤ :=
  ((RationalizedMixedHodgeCat.forget R
    (CanonicalRationalization.Carrier R)
    (CanonicalRationalization.identification R)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj C

/-- Absolute derived Ext out of R(0) for any complex of MHS objects.
This is actual derived-category Hom to the shift C[n], not objectwise
Ext of a cohomology group. -/
abbrev derivedExtFromTateZero
    (U : TateZeroObject R)
    (C : CochainComplex (MHSCat.{0} R) ℤ) (n : ℤ) :=
  letI := HasDerivedCategory.standard (MHSCat.{0} R)
  ((DerivedCategory.singleFunctor (MHSCat.{0} R) 0).obj U.object ⟶
    ((DerivedCategory.Q.obj C)⟦n⟧))

/-- A marking retains the original complex, the shifted rational
weight steps, the unchanged Hodge steps, and the coefficient maps.
The term isomorphisms commute with the actual differentials. -/
structure CoefficientMarkingPresentation
    (C : CochainComplex (MHSCat.{0} R) ℤ)
    (H : GeneralCoefficientMixedHodgeComplex R) (T : NormalizedAbsoluteTent R H) where
  source_eq : H.source.complex = underlyingOriginalRComplex R C
  rational : ∀ i : ℤ, H.rationalized.weighted.complex.X i ≃ₗ[CanonicalRationalization.Carrier R]
    (CanonicalRationalization.Carrier R) ⊗[R] (C.X i).carrier
  native : ∀ i : ℤ, H.native.bifiltered.complex.X i ≃ₗ[ℂ]
    ℂ ⊗[CanonicalRationalization.Carrier R] ((CanonicalRationalization.Carrier R) ⊗[R] (C.X i).carrier)
  rational_differential : ∀ i j : ℤ, ∀ x,
    rational j ((H.rationalized.weighted.complex.d i j).hom x) =
      (C.d i j).linear.baseChange (CanonicalRationalization.Carrier R) (rational i x)
  native_differential : ∀ i j : ℤ, ∀ x,
    native j ((H.native.bifiltered.complex.d i j).hom x) =
      ((C.d i j).linear.baseChange (CanonicalRationalization.Carrier R)).baseChange ℂ (native i x)
  rational_weight : ∀ i m : ℤ,
    ((H.rationalized.weighted.weight i).step m).map (rational i).toLinearMap =
      (C.X i).hodge.weight.step (m+i)
  native_weight : ∀ i m : ℤ,
    ((H.native.bifiltered.weight i).step m).map (native i).toLinearMap =
      (C.X i).hodge.fieldHodge.weight.fieldComplexify.step (m+i)
  native_hodge : ∀ i p : ℤ,
    ((H.native.bifiltered.filtration i).step p).map (native i).toLinearMap =
      (C.X i).hodge.fieldHodge.hodge.step p
  first_denominator_iso : IsIso T.alpha.denominator
  second_denominator_iso : IsIso T.beta.denominator
  first_coefficient_map :
    letI := first_denominator_iso
    let b := T.alpha.numerator ≫ inv T.alpha.denominator
    ∀ i : ℤ, ∀ x,
      rational i (b.f i x) = 1 ⊗ₜ[R]
        ((eqToHom (congrArg (fun D => D.X i) source_eq)) x)
  second_coefficient_map :
    letI := second_denominator_iso
    let b := T.beta.numerator ≫ inv T.beta.denominator
    ∀ i : ℤ, ∀ x, native i (b.chainMap.f i x) =
      1 ⊗ₜ[CanonicalRationalization.Carrier R] (rational i x)

/-- Example 3.37 / formula (III–16): a bounded complex of MHS has a
marking by a genuine mixed Hodge complex, and for a normalized comparison
of that marking its absolute Hodge cohomology computes the actual
derived Ext^n of the entire complex (not Ext^n of H^0 alone). -/
theorem example_3_37 (U : TateZeroObject R)
    (C : CochainComplex (MHSCat.{0} R) ℤ)
    (hboundedBelow : ∃ a : ℤ, C.IsStrictlyGE a)
    (hboundedAbove : ∃ b : ℤ, C.IsStrictlyLE b)
    (hpol : ∀ i : ℤ, ∀ m : ℤ,
      Nonempty (FieldPolarization ((C.X i).hodge.fieldHodge.gradedPure m))) :
    ∃ (H : GeneralCoefficientMixedHodgeComplex R)
      (T : NormalizedAbsoluteTent R H),
      Nonempty (CoefficientMarkingPresentation R C H T) ∧
        ∀ n : ℤ, Nonempty
          (NormalizedAbsoluteTent.absoluteHodgeCohomology R H T n ≃+
            derivedExtFromTateZero R U C n) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
