import CodexAIGCPetersSteenbrinkCh03Sec04DirectImage
import CodexAIGCPetersSteenbrinkCh03Sec04RelativeStatements
import CodexAIGCPetersSteenbrinkCh02KahlerHodgeStatements
import CodexAIGCPetersSteenbrinkCh04ConstantSheafMaps
import CodexAIGCHolomorphicPullbackComplex

/-! The geometric inputs to Examples 3.24 and 3.26, with the actual
constant-sheaf and holomorphic de Rham maps on all three layers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves

open CategoryTheory CategoryTheory.Limits Comparison NativeModuleSheaves
open NativeSheafCoefficients NativeSheafFilteredComplexData Ch02 Ch04

-- Choose the initial object through the existing zero object, instead
-- of searching the general diagram-limit instances for module sheaves.
local instance {K : Type} [CommRing K] {X : TopCat} : HasInitial (Complex K X) :=
  HasZeroObject.hasInitial

local instance {K : Type} [CommRing K] {X : TopCat} : InitialMonoClass (Complex K X) :=
  HasZeroObject.initialMonoClass


private def weightZero (K : Type) [CommRing K] {X : TopCat} (C : Complex K X) :
    Increasing K X C where
  step a := if a < 0 then ⊥ else ⊤
  monotone := by
    intro a b hab
    by_cases hb : b < 0
    · simpa only [if_pos hb, if_pos (show a < 0 by omega)] using
        (le_refl (⊥ : Subobject C))
    · simp only [if_neg hb, le_top]
  degree_lower := by sorry
  degree_upper := by sorry

private theorem weightZero_step (K : Type) [CommRing K] {X : TopCat} (C : Complex K X) (a : ℤ) :
    (weightZero K C).step a = if a < 0 then ⊥ else ⊤ := rfl


private def withWeightZero (K : Type) [CommRing K] {X : TopCat} (C : CochainComplex.Plus (ModuleSheaf K X)) :
    BoundedFiltered K X :=
  ⟨C.obj, C.property, weightZero K C.obj⟩


private def withWeightZeroDeRham (X : AnalyticManifold) : BoundedBifiltered ℂ X.space :=
  ⟨holomorphicDeRham X, (holomorphicDeRhamPlus X).property,
    weightZero ℂ (holomorphicDeRham X), (filteredHolomorphicDeRham X).hodge⟩


private def deRhamWeightedComparison {K : Type} [Field K] [Algebra K ℂ]
    (X : AnalyticManifold)
    (u : (constantPlus K X.space).obj ⟶ ((restrictComplex X.space (algebraMap K ℂ)).obj (holomorphicDeRham X))) :
    SourceLinearWeightedSheafComparison (algebraMap K ℂ) (withWeightZero K (constantPlus K X.space))
      (withWeightZeroDeRham X).weightFrontend :=
  let A := withWeightZero K (constantPlus K X.space)
  let B := (withWeightZeroDeRham X).weightFrontend.restrictCoefficients (algebraMap K ℂ)
  .direct (show A ⟶ B from {
    chainMap := u
    weightMap a := (B.weight.step a).factorThru ((A.weight.step a).arrow ≫ u) (by sorry)
    comm a := Subobject.factorThru_arrow _ _ _ })

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R


/-- The compact Kähler Hodge complex considered as mixed, with W
concentrated at zero and F the actual holomorphic degree filtration. -/
def kahlerMixedSheafComplex (X : AnalyticManifold) [CompactSpace X.space] (ω : KahlerForm X) :
    NativeGeneralSheafMixedHodgeComplex R X.space where
  source := constantPlus R X.space
  rationalized := withWeightZero L (constantPlus L X.space)
  native := withWeightZeroDeRham X
  firstComparison := .direct ⟨constantCoefficientComplex X.space (algebraMap R L)⟩
  secondComparison := deRhamWeightedComparison X
    (constantCoefficientComplex X.space (algebraMap L ℂ) ≫
      (restrictComplex X.space (algebraMap L ℂ)).map (holomorphicConstantAugmentation X))
  firstComparison_sheaf_iso := by sorry
  secondComparison_graded_sheaf_iso := by sorry
  cohomology_finite := (hodgeDeRhamSheafHodgeComplex R X ω).cohomology_finite
  graded_comparison_induced_structure := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry


private def pushAugmentation (K : Type) [CommRing K] {X Y : TopCat} (g : X ⟶ Y)
    (C : CochainComplex.Plus (ModuleSheaf K X)) :
    ((directImage K g).mapHomologicalComplex (.up ℤ)).obj C.obj ⟶ ((pushGodement K g).obj C).obj :=
  ((directImage K g).mapHomologicalComplex (.up ℤ)).map ((nativeBoundedGodementTotalAugmentation K X).app C).hom

private def originalKahlerPullback (K : Type) [CommRing K] {X Y : TopCat} (g : X ⟶ Y) :
    constantComplex K Y ⟶ ((pushGodement K g).obj (constantPlus K X)).obj :=
  (HomologicalComplex.mkHomFromSingle
    (K := ((directImage K g).mapHomologicalComplex (.up ℤ)).obj (constantComplex K X))
    (constantDirectImageUnit K g ≫ (directImage K g).map
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf K X)).inv) (by
        intro j _
        change _ ≫ (directImage K g).map ((constantComplex K X).d 0 j) = 0
        simp only [constantComplex, HomologicalComplex.single_obj_d, CategoryTheory.Functor.map_zero,
          comp_zero])) ≫
    pushAugmentation K g (constantPlus K X)


private def complexKahlerPullback {X Y : AnalyticManifold} (g : X.space ⟶ Y.space)
    (holomorphic : IsHolomorphicMap X Y g) :
    holomorphicDeRham Y ⟶ ((pushGodement ℂ g).obj (holomorphicDeRhamPlus X)).obj :=
  CodexAIGC.HolomorphicPullbackComplex.map g holomorphic ≫
    (directImageTermwiseIso ℂ g (holomorphicDeRham X)).hom ≫
      pushAugmentation ℂ g (holomorphicDeRhamPlus X)


/-- The mixed Hodge pullback of Example 3.26 has the given geometric
pullback on every layer, after the actual Godement augmentation. -/
theorem exists_kahlerMixedPullback {X Y : AnalyticManifold} [CompactSpace X.space] [CompactSpace Y.space]
    (ωX : KahlerForm X) (ωY : KahlerForm Y) (g : X.space ⟶ Y.space) (holomorphic : IsHolomorphicMap X Y g) :
    let A := kahlerMixedSheafComplex R X ωX
    let B := kahlerMixedSheafComplex R Y ωY
    ∃ u : NativeGeneralSheafMixedHodgeComplex.Hom B (lemma_definition_3_25_directImage g A),
      u.source.hom = originalKahlerPullback R g ∧
      u.rationalized.chainMap = originalKahlerPullback L g ∧
      u.native.weighted.chainMap = complexKahlerPullback g holomorphic := by
  sorry


/-- Both geometric examples use the actual pullback above. In
Example 3.24 the map is a closed embedding, and the relative complex
is the same cone shifted by `[-1]`. -/
theorem example_3_26_kahlerCone {X Y : AnalyticManifold} [CompactSpace X.space] [CompactSpace Y.space]
    (ωX : KahlerForm X) (ωY : KahlerForm Y) (g : X.space ⟶ Y.space) (holomorphic : IsHolomorphicMap X Y g) :
    let u := Classical.choose (exists_kahlerMixedPullback R ωX ωY g holomorphic)
    ∃ P : ConeMixedHodgePresentation u, Nonempty (ConeHypercohomologyLongExact u P) := by
  let u := Classical.choose (exists_kahlerMixedPullback R ωX ωY g holomorphic)
  obtain ⟨P⟩ := theorem_3_22_1_sheaf u
  exact ⟨P, theorem_3_22_2_sheafLongExact u P⟩


def example_3_24_kahlerRelative {X Y : AnalyticManifold} [CompactSpace X.space] [CompactSpace Y.space]
    (ωX : KahlerForm X) (ωY : KahlerForm Y) (i : Y.space ⟶ X.space) (holomorphic : IsHolomorphicMap Y X i)
    (_ : Topology.IsClosedEmbedding i.hom) : CochainComplex (ModuleSheaf R X.space) ℤ :=
  (relativePlus (Classical.choose (exists_kahlerMixedPullback R ωY ωX i holomorphic))).obj

theorem example_3_24_kahlerRelativeLongExact {X Y : AnalyticManifold} [CompactSpace X.space] [CompactSpace Y.space]
    (ωX : KahlerForm X) (ωY : KahlerForm Y) (i : Y.space ⟶ X.space) (holomorphic : IsHolomorphicMap Y X i)
    (_ : Topology.IsClosedEmbedding i.hom) :
    let u := Classical.choose (exists_kahlerMixedPullback R ωY ωX i holomorphic)
    ∃ P : ConeMixedHodgePresentation u, Nonempty (ConeHypercohomologyLongExact u P) :=
  example_3_26_kahlerCone R ωY ωX i holomorphic


/-- Example 3.24 on a smooth closed Kähler pair. The shifted cone
contributes the negative of the cone characteristic, and the pushed
term is identified with the characteristic on Y by Lemma 3.25. -/
theorem example_3_24_kahlerRelativeEuler {X Y : AnalyticManifold}
    [CompactSpace X.space] [CompactSpace Y.space]
    (ωX : KahlerForm X) (ωY : KahlerForm Y) (i : Y.space ⟶ X.space)
    (holomorphic : IsHolomorphicMap Y X i) (_ : Topology.IsClosedEmbedding i.hom)
    (P : ConeMixedHodgePresentation (Classical.choose (exists_kahlerMixedPullback R ωY ωX i holomorphic)))
    (E : ConeHypercohomologyLongExact _ P)
    (MY : Sec03_03.SheafCohomologyMHSRealization R Y.space) (degrees : Finset ℤ)
    (hX : SupportsCohomology (kahlerMixedSheafComplex R X ωX) degrees)
    (hY : SupportsCohomology (lemma_definition_3_25_directImage i (kahlerMixedSheafComplex R Y ωY)) degrees)
    (hCone : SupportsCohomology P.mixed degrees) :
    -hodgeGrothendieckEuler P.mixed E.coneHodge degrees =
      hodgeGrothendieckEuler (kahlerMixedSheafComplex R X ωX) E.sourceHodge degrees -
      hodgeGrothendieckEuler (kahlerMixedSheafComplex R Y ωY)
        (MY.object (kahlerMixedSheafComplex R Y ωY)) degrees := by
  let B := lemma_definition_3_25_directImage i (kahlerMixedSheafComplex R Y ωY)
  have htarget : E.targetHodge = E.realization.object B := funext E.targetHodge_eq
  have h := theorem_3_22_3_K0 _ P E degrees hX hY hCone
  change hodgeGrothendieckEuler P.mixed E.coneHodge degrees =
    hodgeGrothendieckEuler B E.targetHodge degrees -
      hodgeGrothendieckEuler (kahlerMixedSheafComplex R X ωX) E.sourceHodge degrees at h
  rw [htarget] at h
  have hy := hodgeGrothendieckEuler_directImage i (kahlerMixedSheafComplex R Y ωY) MY E.realization degrees
  change hodgeGrothendieckEuler B (E.realization.object B) degrees = _ at hy
  rw [hy] at h
  rw [h]
  abel


end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves
