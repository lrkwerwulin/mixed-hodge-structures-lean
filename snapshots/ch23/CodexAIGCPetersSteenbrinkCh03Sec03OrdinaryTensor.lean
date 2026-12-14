import CodexAIGCPetersSteenbrinkCh03Sec03Normalization
import CodexAIGCBifilteredTensor
import CodexAIGCGenericWeightedScalarQuasiIso
import CodexAIGCGenericWeightedScalarCounit

/-! The ordinary tensor in 3.20(2) uses the three actual total complexes
and the tensor of the two coefficient-augmented comparisons. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.OrdinaryTensor

open CategoryTheory Comparison
open scoped TensorProduct

abbrev BoundedModules (R : Type) [CommRing R] := BoundedCochain (ModuleCat R)

def total {R : Type} [CommRing R] (A B : BoundedModules R) : BoundedModules R := by
  let N := Classical.choose A.boundedBelow
  let M := Classical.choose B.boundedBelow
  letI : A.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  letI : B.complex.IsStrictlyGE M := Classical.choose_spec B.boundedBelow
  exact ⟨HomologicalComplex.tensorObj A.complex B.complex, by sorry⟩

def totalMap {R : Type} [CommRing R] {A B C D : BoundedModules R}
    (f : A ⟶ C) (g : B ⟶ D) : total A B ⟶ total C D :=
  HomologicalComplex.tensorHom f g

def weighted {K : Type} [Field K] (A B : BoundedWeightedCochain K) : BoundedWeightedCochain K := by
  let N := Classical.choose A.boundedBelow
  let M := Classical.choose B.boundedBelow
  letI : A.weighted.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  letI : B.weighted.complex.IsStrictlyGE M := Classical.choose_spec B.boundedBelow
  exact ⟨A.weighted.tensor B.weighted N M, by sorry⟩

def weightedMap {K : Type} [Field K] {A B C D : BoundedWeightedCochain K}
    (f : A ⟶ C) (g : B ⟶ D) : weighted A B ⟶ weighted C D where
  chainMap := HomologicalComplex.tensorHom f.chainMap g.chainMap
  weight_preserves := by sorry

def bifiltered (A B : BoundedNativeBifilteredCochain) : BoundedNativeBifilteredCochain := by
  let N := Classical.choose A.boundedBelow
  let M := Classical.choose B.boundedBelow
  letI : A.bifiltered.complex.IsStrictlyGE N := Classical.choose_spec A.boundedBelow
  letI : B.bifiltered.complex.IsStrictlyGE M := Classical.choose_spec B.boundedBelow
  exact ⟨A.bifiltered.tensor B.bifiltered N M, by sorry⟩

theorem weighted_forget {K : Type} [Field K] (A B : BoundedWeightedCochain K) :
    BoundedWeightedCochain.forget.obj (weighted A B) =
      total (BoundedWeightedCochain.forget.obj A) (BoundedWeightedCochain.forget.obj B) := by
  sorry

theorem bifiltered_toWeighted (A B : BoundedNativeBifilteredCochain) :
    (bifiltered A B).toWeighted = weighted A.toWeighted B.toWeighted := by
  sorry

theorem totalMap_quasiIso {K : Type} [Field K] {A B C D : BoundedModules K}
    (f : A ⟶ C) (g : B ⟶ D)
    (hf : BoundedCochain.quasiIso _ f) (hg : BoundedCochain.quasiIso _ g) :
    BoundedCochain.quasiIso _ (totalMap f g) := by
  sorry

theorem weightedMap_quasiIso {K : Type} [Field K] {A B C D : BoundedWeightedCochain K}
    (f : A ⟶ C) (g : B ⟶ D)
    (hf : BoundedWeightedCochain.filteredQuasiIso f) (hg : BoundedWeightedCochain.filteredQuasiIso g) :
    BoundedWeightedCochain.filteredQuasiIso (weightedMap f g) := by
  sorry

section Coefficients

variable {R S : Type} [CommRing R] [Field S] (f : R →+* S)

def unit (A : BoundedModules R) :
    A ⟶ (restrictBoundedCochain f).obj ((extendBoundedCochain f).obj A) :=
  complexUnadjoint (ModuleCat.extendRestrictScalarsAdj f) (.up ℤ) (𝟙 ((extendBoundedCochain f).obj A).complex)

/-- The tensor comparison for restriction of scalars is fixed by the
balanced tensor map on pure tensors in each summand. -/
theorem exists_restrictionTensor (A B : BoundedModules S) :
    ∃! u : total ((restrictBoundedCochain f).obj A) ((restrictBoundedCochain f).obj B) ⟶
        (restrictBoundedCochain f).obj (total A B),
      ∀ (i j n : ℤ) (h : i+j=n) (x : A.complex.X i) (y : B.complex.X j),
        u.f n (HomologicalComplex.ιTensorObj ((restrictBoundedCochain f).obj A).complex
          ((restrictBoundedCochain f).obj B).complex i j n h
          ((show ((restrictBoundedCochain f).obj A).complex.X i from x) ⊗ₜ[R]
            (show ((restrictBoundedCochain f).obj B).complex.X j from y))) =
          HomologicalComplex.ιTensorObj A.complex B.complex i j n h (x ⊗ₜ[S] y) := by
  sorry

def restrictionTensor (A B : BoundedModules S) :=
  Classical.choose (exists_restrictionTensor f A B)

private def augmentedComparison (hf : f.Flat) {A : BoundedModules R} {B : BoundedModules S}
    (p : SourceLinearCoefficientPseudoMorphism f A B) :
    let W := BoundedCochain.quasiIso (ModuleCat S)
    W.Q.obj ((extendBoundedCochain f).obj A) ⟶ W.Q.obj B :=
  let W := BoundedCochain.quasiIso (ModuleCat S)
  (extendPseudoMorphism f hf p).realize W.Q (Localization.inverts W.Q W) ≫
    W.Q.map (coefficientCounit f B)

theorem exists_augmentedFraction (hf : f.Flat) {A : BoundedModules R} {B : BoundedModules S}
    (p : SourceLinearCoefficientPseudoMorphism f A B) :
    Nonempty (AugmentedLeftFraction (W := BoundedCochain.quasiIso (ModuleCat S))
      (augmentedComparison f hf p)) := by
  sorry

def firstComparison (hf : f.Flat) {A A' : BoundedModules R} {B B' : BoundedModules S}
    (p : SourceLinearCoefficientPseudoMorphism f A B) (q : SourceLinearCoefficientPseudoMorphism f A' B') :
    SourceLinearCoefficientPseudoMorphism f (total A A') (total B B') := by
  let P := Classical.choice (exists_augmentedFraction f hf p)
  let Q := Classical.choice (exists_augmentedFraction f hf q)
  let e := totalMap (unit f A) (unit f A') ≫ restrictionTensor f
    ((extendBoundedCochain f).obj A) ((extendBoundedCochain f).obj A')
  let n := totalMap P.numerator Q.numerator
  let d := totalMap P.denominator Q.denominator
  exact ⟨_, e ≫ (restrictBoundedCochain f).map n, .backward .nil,
    .backward ((restrictBoundedCochain f).map d)
      (restrictBoundedCochain_quasiIso f d
        (totalMap_quasiIso _ _ P.denominator_quasiIso Q.denominator_quasiIso)) (.nil _)⟩

end Coefficients

section ComplexCoefficients

open BoundedWeightedCochain
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

private def complexUnit (A : BoundedWeightedCochain K) :
    A ⟶ restrict (algebraMap K ℂ) (scalarComplex A) where
  chainMap := unit (algebraMap K ℂ) (forget.obj A)
  weight_preserves := by sorry

private def weightedRestrictionTensor (A B : BoundedWeightedCochain ℂ) :
    weighted (restrict (algebraMap K ℂ) A) (restrict (algebraMap K ℂ) B) ⟶
      restrict (algebraMap K ℂ) (weighted A B) where
  chainMap := restrictionTensor (algebraMap K ℂ) (forget.obj A) (forget.obj B)
  weight_preserves := by sorry

private theorem restrictedWeightedMap_quasiIso {A B : BoundedWeightedCochain ℂ}
    (u : A ⟶ B) (h : filteredQuasiIso u) :
    filteredQuasiIso ((restrictFunctor (algebraMap K ℂ)).map u) := by
  sorry

private def augmentedWeightedComparison {A : BoundedWeightedCochain K} {B : BoundedWeightedCochain ℂ}
    (p : PseudoMorphism filteredQuasiIso A (restrict (algebraMap K ℂ) B)) :
    filteredQuasiIso.Q.obj (scalarComplex A) ⟶ filteredQuasiIso.Q.obj B :=
  (p.map (V := filteredQuasiIso) scalarWeightedFunctor scalarWeightedMap_filteredQuasiIso).realize
    filteredQuasiIso.Q (Localization.inverts filteredQuasiIso.Q filteredQuasiIso) ≫
    filteredQuasiIso.Q.map (scalarWeightedCounit B)

theorem exists_augmentedWeightedFraction {A : BoundedWeightedCochain K} {B : BoundedWeightedCochain ℂ}
    (p : PseudoMorphism filteredQuasiIso A (restrict (algebraMap K ℂ) B)) :
    Nonempty (AugmentedLeftFraction (W := filteredQuasiIso) (augmentedWeightedComparison p)) := by
  sorry

def secondComparison {A A' : BoundedWeightedCochain K} {B B' : BoundedWeightedCochain ℂ}
    (p : PseudoMorphism filteredQuasiIso A (restrict (algebraMap K ℂ) B))
    (q : PseudoMorphism filteredQuasiIso A' (restrict (algebraMap K ℂ) B')) :
    PseudoMorphism filteredQuasiIso (weighted A A') (restrict (algebraMap K ℂ) (weighted B B')) := by
  let P := Classical.choice (exists_augmentedWeightedFraction p)
  let Q := Classical.choice (exists_augmentedWeightedFraction q)
  let F := restrictFunctor (algebraMap K ℂ)
  let e := weightedMap (complexUnit A) (complexUnit A') ≫
    weightedRestrictionTensor (K := K) (scalarComplex A) (scalarComplex A')
  let n := weightedMap P.numerator Q.numerator
  let d := weightedMap P.denominator Q.denominator
  exact ⟨_, e ≫ F.map n, .backward .nil, .backward (F.map d)
    (restrictedWeightedMap_quasiIso d (weightedMap_quasiIso _ _
      P.denominator_quasiIso Q.denominator_quasiIso)) (.nil _)⟩

end ComplexCoefficients

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R

/-- Lemma 3.20(2) for an original-coefficient representative whose
actual ordinary tensor has finite cohomology in each degree. -/
def lemma_3_20_2_tensor (A B : GeneralCoefficientMixedHodgeComplex R)
    (finite : ∀ n : ℤ, Module.Finite R ((total A.source B.source).complex.homology n)) :
    GeneralCoefficientMixedHodgeComplex R where
  source := total A.source B.source
  cohomology_finite := finite
  rationalized := weighted A.rationalized B.rationalized
  native := bifiltered A.native B.native
  firstComparison := by
    rw [weighted_forget]
    exact firstComparison (R := R) (S := L) (algebraMap R L)
      (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
      A.firstComparison B.firstComparison
  firstComparison_iso := by sorry
  secondComparison := by
    change PseudoMorphism BoundedWeightedCochain.filteredQuasiIso (weighted A.rationalized B.rationalized)
      (BoundedWeightedCochain.restrict (algebraMap L ℂ) (bifiltered A.native B.native).toWeighted)
    rw [bifiltered_toWeighted]
    exact secondComparison (K := L) A.secondComparison B.secondComparison
  secondComparison_graded_iso := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.OrdinaryTensor
