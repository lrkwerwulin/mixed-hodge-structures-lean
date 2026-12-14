import CodexAIGCPetersSteenbrinkCh05Sec03EuclideanSingularComparison
import CodexAIGCPetersSteenbrinkCh05Sec03SmoothEuclideanBridge
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMHSStatements
import CodexAIGCFieldMixedTransport

/-!
# Chapter V: the Chapter-IV MHS on the actual singular cohomology carrier

Chapter IV already supplies the canonical logarithmic MHS and its actual
algebraic pullbacks on constant-sheaf cohomology. The previous smooth
Chapter-V adapter uses that same sheaf carrier. Here the prescribed rational
singular/sheaf comparison transports those existing filtrations to the
ACTUAL integer-graded singular cochains used by the relative theory.

The two filtration formulas and the underlying pullback equality are part
of the interface. No independently chosen MHS is compared by assertion.
Quasi-compactness is retained explicitly for the certified Euclidean bridge.
This does not construct the still-missing relative mixed Hodge complex.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.SmoothSingularMHS
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- The specified comparison; its target is definitionally the existing
Chapter-IV ordinary cohomology of the same analytic space. -/
abbrev singularSheafIso (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n : ℤ) :
    AbsoluteBetti U.analytic.space n ≅ ordinaryCohomology ℚ U.analytic.space n :=
  (euclideanOfSmooth U).singularComparisonIso n

/-- Chapter IV's actual filtrations transported along the prescribed
comparison, yielding the AbsoluteMixed object used by relative statements. -/
def absoluteMixed (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n : ℤ) :
    AbsoluteMixed U.analytic.space n := by
  letI : FiniteDimensional ℚ (AbsoluteBetti U.analytic.space n) :=
    (euclideanOfSmooth U).singularBetti_finiteDimensional n
  letI := (varietyMHSCat U n).finite
  exact ⟨inferInstance, (varietyMHS U n).transport (singularSheafIso U n).toLinearEquiv⟩

/-- The same singular-cohomology MHS as an object of the existing category. -/
def mhsObject (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n : ℤ) : FieldMixedHodgeCat ℚ where
  carrier := AbsoluteBetti U.analytic.space n
  finite := (absoluteMixed U n).finite
  hodge := (absoluteMixed U n).mixed

/-- Exact weight filtration on singular cohomology: inverse image of the
Chapter-IV weight step under the canonical singular/sheaf comparison. -/
theorem weight_step (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n m : ℤ) :
    (mhsObject U n).hodge.weight.step m =
      ((varietyMHS U n).weight.step m).comap (singularSheafIso U n).hom.hom := rfl

/-- Exact Hodge filtration, using complexification of that same map. -/
theorem hodge_step (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n p : ℤ) :
    (mhsObject U n).hodge.hodge.step p =
      ((varietyMHS U n).hodge.step p).comap
        ((singularSheafIso U n).hom.hom.baseChange ℂ) := rfl

/-- The canonical comparison is an actual MHS isomorphism; the existing
transportMap and transportInv provide its two filtration-preserving maps. -/
def comparisonMHSIso (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n : ℤ) :
    mhsObject U n ≅ varietyMHSCat U n := by
  letI := (absoluteMixed U n).finite
  let e := (singularSheafIso U n).toLinearEquiv
  refine {
    hom := (varietyMHS U n).transportMap e
    inv := (varietyMHS U n).transportInv e
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · apply fieldMixedHodgeMorphism_ext
    ext x
    exact e.symm_apply_apply x
  · apply fieldMixedHodgeMorphism_ext
    ext x
    exact e.apply_symm_apply x

@[simp] theorem comparisonMHSIso_hom_linear (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n : ℤ) :
    (comparisonMHSIso U n).hom.linear = (singularSheafIso U n).hom.hom := rfl

@[simp] theorem comparisonMHSIso_inv_linear (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (n : ℤ) :
    (comparisonMHSIso U n).inv.linear = (singularSheafIso U n).inv.hom := rfl

variable {U V : SmoothVariety}
  [AlgebraicGeometry.QuasiCompact U.toBase]
  [AlgebraicGeometry.QuasiCompact V.toBase]

/-- Pullback as an MHS morphism, formed from the existing geometric
Chapter-IV pullback and the specified comparisons on the two spaces. -/
def pullback (f : VarietyMorphism U V) (n : ℤ) :
    mhsObject V n ⟶ mhsObject U n :=
  (comparisonMHSIso V n).hom ≫ varietyHodgePullback f n ≫
    (comparisonMHSIso U n).inv

/-- Its underlying map is precisely the pullback on actual singular
cochains, rather than an unspecified map between isomorphic carriers. -/
theorem pullback_linear (f : VarietyMorphism U V) (n : ℤ) :
    (pullback f n).linear =
      (HomologicalComplex.homologyMap (singularCochainPullback f.analyticMap) n).hom := by
  let eU := singularSheafIso U n
  let eV := singularSheafIso V n
  let s := HomologicalComplex.homologyMap (singularCochainPullback f.analyticMap) n
  have h : s ≫ eU.hom = eV.hom ≫ ordinaryContinuousPullback ℚ f.analyticMap n :=
    EuclideanAnalytification.singularComparisonIso_naturality
      (euclideanOfSmooth U) (euclideanOfSmooth V) f.analyticMap n
  have hc : eV.hom ≫ ordinaryContinuousPullback ℚ f.analyticMap n ≫ eU.inv = s := by
    rw [← Category.assoc, ← h]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change eU.inv.hom.comp ((ordinaryContinuousPullback ℚ f.analyticMap n).hom.comp
    eV.hom.hom) = s.hom
  exact congrArg (fun q => q.hom) hc

/-- The smooth absolute endpoint required by Chapter V's relative theory
now comes with a morphism whose underlying arrow is the prescribed one. -/
theorem exists_prescribed_singular_pullback (f : VarietyMorphism U V) (n : ℤ) :
    ∃ g : mhsObject V n ⟶ mhsObject U n,
      g.linear =
        (HomologicalComplex.homologyMap (singularCochainPullback f.analyticMap) n).hom :=
  ⟨pullback f n, pullback_linear f n⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.SmoothSingularMHS
