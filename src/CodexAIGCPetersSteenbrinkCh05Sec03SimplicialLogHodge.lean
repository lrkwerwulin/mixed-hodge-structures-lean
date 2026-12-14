import CodexAIGCPetersSteenbrinkCh04Sec03MixedHodgeComplexes
import CodexAIGCPetersSteenbrinkCh05Sec01DerivedDescent
import Mathlib.Topology.Sheaves.Functors

/-!
# Peters–Steenbrink §5.3.1, Definitions 5.31–5.32.

We reuse the *actual* Ch IV logarithmic mixed Hodge complex
Hdg(X log D) on a smooth compactification of U with simple-normal-
crossings boundary. At semisimplicial level q, Definition 5.32
requires exactly:
  W_m on q-level = (ε_q)_* W_(m+q) Hdg(X_q log D_q)
  F^p on q-level = (ε_q)_* F^p Hdg(X_q log D_q).

The weight SHIFT BY q is encoded by a real subcomplex of the
already constructed sheaf MHC, not a placeholder numerical label.
The totalized mixed Hodge complex and canonical descent comparison
still require functorial Godement filtered maps across distinct spaces:
a separate WP-3 proof obligation rather than an assumption on
individual weight terms.

These level models cover log pairs without whole components of
the ambient contained in D; support for zeroed whole components
is an explicit remaining generality gap.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory Opposite
open CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeGodement

/-- A genuine proper logarithmic pair (ambient,D), with an actual
good compactification of its smooth open part and augmentation to Y. -/
structure LogPairLevel (Y : TopCat) where
  smoothOpen : SmoothVariety
  compactification : GoodCompactification smoothOpen
  augmentation : compactification.ambient.analytic.space ⟶ Y

/-- The actual Ch IV mixed Hodge complex of sheaves on the compact
smooth ambient variety at one semisimplicial level. -/
def LogPairLevel.hodgeComplex {Y : TopCat} (L : LogPairLevel Y) :=
  hodgeDeRhamSheafMHC L.compactification

/-- Equation (V–13) source: the q-th rational weight summand in W_m
of the TOTAL complex is W_(m+q) at level q; this is the true
weight-filtered subcomplex of the Ch IV MHC. -/
def LogPairLevel.shiftedWeight
    {Y : TopCat} (L : LogPairLevel Y) (q : ℕ) (m : ℤ) :=
  (L.hodgeComplex.rationalized.weight.step (m + (q : ℤ)) :
    Subobject L.hodgeComplex.rationalized.complex)

/-- The Hodge F^p filtration is NOT shifted along the simplex index q. -/
def LogPairLevel.unshiftedHodge
    {Y : TopCat} (L : LogPairLevel Y) (_q : ℕ) (p : ℤ) :=
  (L.hodgeComplex.native.hodge.step p :
    Subobject L.hodgeComplex.native.complex)

@[simp] theorem LogPairLevel.shiftedWeight_def
    {Y : TopCat} (L : LogPairLevel Y) (q : ℕ) (m : ℤ) :
    L.shiftedWeight q m = L.hodgeComplex.rationalized.weight.step (m+(q:ℤ)) :=
  rfl

@[simp] theorem LogPairLevel.unshiftedHodge_def
    {Y : TopCat} (L : LogPairLevel Y) (q : ℕ) (p : ℤ) :
    L.unshiftedHodge q p = L.hodgeComplex.native.hodge.step p :=
  rfl

/-- The q-level ordinary, termwise direct image of the rational complex.
Its identification with a derived direct image is a separate comparison. -/
def LogPairLevel.pushforwardRational
    {Y : TopCat} (L : LogPairLevel Y) :
    CochainComplex (ModuleSheaf RationalCoefficients Y) ℤ := by
  let P := TopCat.Sheaf.pushforward (ModuleCat RationalCoefficients) L.augmentation
  letI : P.PreservesZeroMorphisms := by infer_instance
  exact (P.mapHomologicalComplex (.up ℤ)).obj
    L.hodgeComplex.rationalized.complex

/-- The weight-m step in the q-level ordinary rational direct image.
Uses actual pushforward of the shifted weight SUBCOMPLEX. -/
def LogPairLevel.pushforwardShiftedWeight
    {Y : TopCat} (L : LogPairLevel Y) (q : ℕ) (m : ℤ) :
    CochainComplex (ModuleSheaf RationalCoefficients Y) ℤ := by
  let P := TopCat.Sheaf.pushforward (ModuleCat RationalCoefficients) L.augmentation
  letI : P.PreservesZeroMorphisms := by infer_instance
  exact (P.mapHomologicalComplex (.up ℤ)).obj
    (L.shiftedWeight q m : CochainComplex
      (ModuleSheaf RationalCoefficients L.compactification.ambient.analytic.space) ℤ)

/-- The levelwise analytic spaces must actually form a semisimplicial
space, rather than an unrelated family; each is identified with the
given ambient complex variety's analytic space. -/
structure SemiSimplicialLogPair (Y : TopCat) where
  level : SemiSimplexCategory → LogPairLevel Y
  spaces : SemiSimplexCategoryᵒᵖ ⥤ TopCat
  levelIso : ∀ q : SemiSimplexCategory,
    spaces.obj (op q) ≅ (level q).compactification.ambient.analytic.space
  augmented : ∀ q : SemiSimplexCategory,
    spaces.obj (op q) ⟶ Y
  augmented_eq : ∀ q,
    (augmented q) ≫ (𝟙 Y) =
      (levelIso q).hom ≫ (level q).augmentation
  augmented_naturality : ∀ {q r : SemiSimplexCategory} (f : q ⟶ r),
    spaces.map f.op ≫ augmented q = augmented r

/-- The actual inclusion of the shifted W_(m+q) step into
the full q-level ordinary rational logarithmic complex. -/
def LogPairLevel.pushforwardShiftedWeightInclusion
    {Y : TopCat} (L : LogPairLevel Y) (q : ℕ) (m : ℤ) :
    L.pushforwardShiftedWeight q m ⟶ L.pushforwardRational := by
  let P := TopCat.Sheaf.pushforward (ModuleCat RationalCoefficients) L.augmentation
  letI : P.PreservesZeroMorphisms := by infer_instance
  exact (P.mapHomologicalComplex (.up ℤ)).map (L.shiftedWeight q m).arrow

/-- Object-and-inclusion coherence for rational logarithmic levels.
The component isomorphisms identify the actual W_(m+q) inclusions.
This structure does not identify horizontal maps with geometric pullbacks;
that extra requirement is separate from these level identifications. -/
structure CoherentSimplicialLogWeight (Y : TopCat)
    (L : SemiSimplicialLogPair Y) where
  cochains : SemiSimplexCategory ⥤
    CochainComplex (ModuleSheaf RationalCoefficients Y) ℤ
  termIso : ∀ q : SemiSimplexCategory,
    cochains.obj q ≅ (L.level q).pushforwardRational
  weight : ∀ (q : SemiSimplexCategory) (m : ℤ),
    CochainComplex (ModuleSheaf RationalCoefficients Y) ℤ
  weightIso : ∀ (q : SemiSimplexCategory) (m : ℤ),
    weight q m ≅ (L.level q).pushforwardShiftedWeight q.len m
  inclusion : ∀ (q : SemiSimplexCategory) (m : ℤ),
    weight q m ⟶ cochains.obj q
  inclusion_agrees : ∀ (q : SemiSimplexCategory) (m : ℤ),
    inclusion q m ≫ (termIso q).hom =
      (weightIso q m).hom ≫
        (L.level q).pushforwardShiftedWeightInclusion q.len m

/-- Partial level-model existence with the correctly shifted W filtration.
Despite the historical declaration name, this type contains neither a
total complex nor an identification of its horizontal maps with geometric
pullbacks. A geometric and derived realization requires further data. -/
theorem definition_5_32_coherent_total_exists (Y : TopCat)
    (L : SemiSimplicialLogPair Y) :
    Nonempty (CoherentSimplicialLogWeight Y L) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
