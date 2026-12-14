import CodexAIGCPetersSteenbrinkCh04Sec05Geometry
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomology
import CodexAIGCFieldMixedProducts

/-! IV.5.1: the MHS on the actual cohomology of the variety, compactification
independence and algebraic functoriality. The topological transport is the
canonical continuous pullback, not an arbitrary vector-space isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def transportMixedHodgeQ {V W : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (H : FieldMixedHodgeStructure ℚ V) (e : V ≃ₗ[ℚ] W) :
    FieldMixedHodgeStructure ℚ W where
  weight := {
    step := fun m => (H.weight.step m).map e.toLinearMap
    monotone := by intro a b h; exact Submodule.map_mono (H.weight.monotone h)
    bounded := (H.weight.map e.toLinearMap e.surjective).bounded }
  hodge := {
    step := fun p => (H.hodge.step p).map (e.toLinearMap.baseChange ℂ)
    antitone := by intro a b h; exact Submodule.map_mono (H.hodge.antitone h)
    bounded := by
      have hec : Function.Surjective (e.toLinearMap.baseChange ℂ) :=
        (e.baseChange ℚ ℂ V W).surjective
      exact (H.hodge.map (e.toLinearMap.baseChange ℂ) hec).bounded }
  graded_pure := (CodexAIGC.MixedHodge.FieldMixedMapTransport.push H e).graded_pure

def compactificationCohomologyIso {U : SmoothVariety} (C : GoodCompactification U)
    (k : ℤ) :
    ordinaryCohomology ℚ (TopCat.of C.divisor.analytic.openComplement) k ≅
      ordinaryCohomology ℚ U.analytic.space k :=
  homeomorphismCohomologyIso ℚ (S := U.analytic.space)
    (T := TopCat.of C.divisor.analytic.openComplement) C.complementEquiv k

def varietyMHSFromCompactification {U : SmoothVariety}
    (C : GoodCompactification U) (k : ℤ) :
    FieldMixedHodgeStructure ℚ (ordinaryCohomology ℚ U.analytic.space k) :=
  transportMixedHodgeQ (cohomologyMHS C k) (compactificationCohomologyIso C k).toLinearEquiv

/-- Proposition 4.18, first assertion, as equality of the actual two filtrations. -/
theorem proposition_4_18_independence {U : SmoothVariety}
    (C E : GoodCompactification U) (k : ℤ) :
    varietyMHSFromCompactification C k = varietyMHSFromCompactification E k := by sorry

def selectedGoodCompactification (U : SmoothVariety) :=
  Classical.choice (exists_goodCompactification U)

def varietyMHS (U : SmoothVariety) (k : ℤ) :=
  varietyMHSFromCompactification (selectedGoodCompactification U) k

def varietyMHSCat (U : SmoothVariety) (k : ℤ) : FieldMixedHodgeCat ℚ where
  carrier := ordinaryCohomology ℚ U.analytic.space k
  hodge := varietyMHS U k

/-- Existence of compatible compactifications of an algebraic map, with the
actual commutative square. No equality of inverse-image boundary supports is
assumed: a boundary component may map to the interior of the target. -/
theorem exists_compactifiedAlgebraicMap {U V : SmoothVariety}
    (f : VarietyMorphism U V) :
    ∃ C : GoodCompactification U, ∃ E : GoodCompactification V,
      ∃ g : VarietyMorphism C.ambient E.ambient,
        C.openEmbedding.algebraic ≫ g.algebraic =
          f.algebraic ≫ E.openEmbedding.algebraic ∧
        C.openEmbedding.analyticMap ≫ g.analyticMap =
          f.analyticMap ≫ E.openEmbedding.analyticMap := by sorry

def varietyHodgePullback {U V : SmoothVariety} (f : VarietyMorphism U V) (k : ℤ) :
    varietyMHSCat V k ⟶ varietyMHSCat U k where
  linear := (ordinaryContinuousPullback ℚ f.analyticMap k).hom
  weight_preserves := by sorry
  hodge_preserves := by sorry

/-- Proposition 4.18, second assertion; the underlying map is ordinary pullback. -/
theorem proposition_4_18_functorial {U V : SmoothVariety}
    (f : VarietyMorphism U V) (k : ℤ) :
    ∃ u : varietyMHSCat V k ⟶ varietyMHSCat U k,
      u.linear = (ordinaryContinuousPullback ℚ f.analyticMap k).hom :=
  ⟨varietyHodgePullback f k,rfl⟩

theorem varietyHodgePullback_comp {U V W : SmoothVariety}
    (f : VarietyMorphism U V) (g : VarietyMorphism V W) (k : ℤ) :
    varietyHodgePullback (f.compose g) k =
      varietyHodgePullback g k ≫ varietyHodgePullback f k := by
  apply fieldMixedHodgeMorphism_ext
  exact congrArg (fun u => u.hom) (ordinaryContinuousPullback_comp ℚ f.analyticMap g.analyticMap k)

/-- Purity is concentration of the existing weight filtration. -/
def MHSHasPureWeight {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (H : FieldMixedHodgeStructure ℚ V) (w : ℤ) : Prop :=
  ∀ m, H.weight.step m = if m < w then ⊥ else ⊤

theorem projectiveCohomology_pure (X : ProjectiveVariety) (k : ℤ) :
    MHSHasPureWeight (varietyMHS X.variety k) k := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
