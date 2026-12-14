import CodexAIGCPetersSteenbrinkCh03Sec05DecalageStatements
import CodexAIGCPetersSteenbrinkCh03Sec03Normalization
import CodexAIGCGeneralCoefficientMixedHodgeComplex
import CodexAIGCBoundedCoefficientComparisons
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Peters–Steenbrink §3.5.2: absolute Hodge cohomology

The general coefficient mixed Hodge complex is a *real* input
GeneralCoefficientMixedHodgeComplex R. The five cochain complexes in
the Beilinson tent are built from that actual source, its weight-filtered
rationalization, and its doubly filtered complexification (with DecW
and F). A normalization consists of explicit chain maps, not arbitrary
"absolute cohomology" placeholders.

The differential of the Beilinson comparison:
  δ(k,k_Q,k_C) = (α₁ k − α₂ k_Q, β₁ k_Q − β₂ k_C).
Absolute Hodge cohomology is actual H^n(Cone(δ)[−1]).
Proving existence/canonical independence of normalized comparisons remains
a separate verification obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
open CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge.Comparison

variable (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R]

abbrev RComplex := CochainComplex (ModuleCat R) ℤ

/-- Honest restriction of scalars on complexes of modules. -/
def restrictComplex {S : Type} [CommRing S] (f : R →+* S)
    (C : CochainComplex (ModuleCat S) ℤ) : RComplex R :=
  ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

variable (H : GeneralCoefficientMixedHodgeComplex R)

/-- The first source of the normalized tent is exactly the original
coefficient-R complex from the mixed Hodge complex. -/
abbrev originalAbsoluteComplex : RComplex R := H.source.complex

/-- Rationalized complex viewed as a complex of R-modules. -/
def rationalAbsoluteFull : RComplex R :=
  restrictComplex R (algebraMap R (CanonicalRationalization.Carrier R))
    H.rationalized.weighted.complex

/-- The precise (Dec W)_0 rationalized subcomplex. -/
def rationalAbsoluteWeightZero : RComplex R :=
  restrictComplex R (algebraMap R (CanonicalRationalization.Carrier R))
    (decWeightComplex H.rationalized.weighted 0)

/-- The native complexified complex, restricted to R. -/
def complexAbsoluteFull : RComplex R :=
  restrictComplex R (algebraMap R ℂ) H.native.bifiltered.complex

/-- The precise ((Dec W)_0 ∩ F^0) native subcomplex. -/
def complexAbsoluteWeightHodgeZero : RComplex R :=
  restrictComplex R (algebraMap R ℂ)
    (decWeightHodgeComplex H.native.bifiltered 0 0)

/-- The canonical inclusion (Dec W)_0 rationalized → full rationalized. -/
def rationalAbsoluteInclusion :
    rationalAbsoluteWeightZero R H ⟶ rationalAbsoluteFull R H :=
  ((ModuleCat.restrictScalars (algebraMap R (CanonicalRationalization.Carrier R))).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (decWeightInclusion H.rationalized.weighted 0)

/-- The canonical inclusion (Dec W)_0∩F^0 native → full native. -/
def complexAbsoluteInclusion :
    complexAbsoluteWeightHodgeZero R H ⟶ complexAbsoluteFull R H :=
  ((ModuleCat.restrictScalars (algebraMap R ℂ)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (decWeightHodgeInclusion H.native.bifiltered 0 0)

/-- The normalization realizes the actual two input comparison arrows in
their respective localizations. Its apices are the targets in the tent. -/
abbrev NormalizedAbsoluteTent := Sec03_03.MixedComparisonNormalization H

namespace NormalizedAbsoluteTent

private abbrev K := CanonicalRationalization.Carrier R

variable (N : NormalizedAbsoluteTent R H)

def rationalTarget : RComplex R := N.alpha.apex.complex

def complexTarget : RComplex R :=
  restrictComplex R (algebraMap R (K R)) (decWeightComplex N.beta.apex.weighted 0)

def complexTargetFull : RComplex R :=
  restrictComplex R (algebraMap R (K R)) N.beta.apex.weighted.complex

def complexTargetInclusion : complexTarget R H N ⟶ complexTargetFull R H N :=
  ((ModuleCat.restrictScalars (algebraMap R (K R))).mapHomologicalComplex (.up ℤ)).map
    (decWeightInclusion N.beta.apex.weighted 0)

def betaNumeratorFull : rationalAbsoluteFull R H ⟶ complexTargetFull R H N :=
  ((ModuleCat.restrictScalars (algebraMap R (K R))).mapHomologicalComplex (.up ℤ)).map
    N.beta.numerator.chainMap

theorem complexAbsolute_restrict :
    restrictComplex R (algebraMap R (K R))
      ((BoundedWeightedCochain.restrict (algebraMap (K R) ℂ) H.native.toWeighted).weighted.complex) =
      complexAbsoluteFull R H := by
  sorry

def betaDenominatorFull : complexAbsoluteFull R H ⟶ complexTargetFull R H N :=
  eqToHom (complexAbsolute_restrict R H).symm ≫
    ((ModuleCat.restrictScalars (algebraMap R (K R))).mapHomologicalComplex (.up ℤ)).map
      N.beta.denominator.chainMap

theorem exists_betaNumerator : ∃! b : rationalAbsoluteWeightZero R H ⟶ complexTarget R H N,
    b ≫ complexTargetInclusion R H N =
      rationalAbsoluteInclusion R H ≫ betaNumeratorFull R H N := by
  sorry

theorem exists_betaDenominator : ∃! b : complexAbsoluteWeightHodgeZero R H ⟶ complexTarget R H N,
    b ≫ complexTargetInclusion R H N =
      complexAbsoluteInclusion R H ≫ betaDenominatorFull R H N := by
  sorry

/-- The actual comparison differential for the normalized fractions.
The two components are the signed differences of the two comparison
arrows on the displayed décalage subcomplexes. -/
def delta : ((originalAbsoluteComplex R H ⊞ rationalAbsoluteWeightZero R H) ⊞
      complexAbsoluteWeightHodgeZero R H) ⟶ (rationalTarget R H N ⊞ complexTarget R H N) := by
  let A := originalAbsoluteComplex R H
  let B := rationalAbsoluteWeightZero R H
  let C := complexAbsoluteWeightHodgeZero R H
  let S : RComplex R := (A ⊞ B) ⊞ C
  let a₁ : A ⟶ rationalTarget R H N := N.alpha.numerator
  let a₂ : rationalAbsoluteFull R H ⟶ rationalTarget R H N := N.alpha.denominator
  let p₁ : S ⟶ A := (biprod.fst : S ⟶ A ⊞ B) ≫ biprod.fst
  let p₂ : S ⟶ B := (biprod.fst : S ⟶ A ⊞ B) ≫ biprod.snd
  let p₃ : S ⟶ C := biprod.snd
  exact biprod.lift (p₁ ≫ a₁ - p₂ ≫ rationalAbsoluteInclusion R H ≫ a₂)
    (p₂ ≫ Classical.choose (exists_betaNumerator R H N) -
      p₃ ≫ Classical.choose (exists_betaDenominator R H N))

/-- The absolute Hodge complex attached to a compatible normalization
of the original comparisons. -/
def absoluteHodgeComplex : RComplex R := (CochainComplex.mappingCone (delta R H N))⟦(-1 : ℤ)⟧

theorem absoluteComplex_independent (M : Sec03_03.MixedComparisonNormalization H) :
    letI := HasDerivedCategory.standard (ModuleCat R)
    Nonempty (DerivedCategory.Q.obj (absoluteHodgeComplex R H N) ≅
      DerivedCategory.Q.obj (absoluteHodgeComplex R H M)) := by
  sorry

/-- Absolute Hodge cohomology is the cohomology of the shifted comparison cone. -/
abbrev absoluteHodgeCohomology (n : ℤ) :=
  (absoluteHodgeComplex R H N).homology n

end NormalizedAbsoluteTent

theorem normalizedAbsoluteTent_exists : Nonempty (NormalizedAbsoluteTent R H) :=
  Sec03_03.remark_3_15_normalization H

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
