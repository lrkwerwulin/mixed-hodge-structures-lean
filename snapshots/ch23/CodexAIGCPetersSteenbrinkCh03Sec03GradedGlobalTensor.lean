import CodexAIGCPetersSteenbrinkCh03Sec03DerivedSectionsTensor
import CodexAIGCPetersSteenbrinkCh02DerivedGlobal
import CodexAIGCBifilteredTensor
import CodexAIGCCochainDirectSumMaps
import CodexAIGCDirectSumSubspaces

/-! Weight-graded Künneth conditions for a valid sheaf form of 3.20.
The comparison on each summand is the actual derived sections product,
followed by the specified map to the weight grade of the tensor complex. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory CategoryTheory.Limits Comparison NativeModuleSheaves NativeSheafFilteredComplexData
open Ch02

variable (K : Type) [Field K] (X : TopCat)
variable {Y : TopCat}

def gradesTensor (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (m a : ℤ) :=
  tensorBounded K ((nativeGodementSectionsBoundedFunctor K X).obj (weightedGradedPlus A a))
    ((nativeGodementSectionsBoundedFunctor K Y).obj (weightedGradedPlus B (m-a)))

def gradedTensorSum (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (m : ℤ) :
    BoundedCochain (ModuleCat K) :=
  ⟨CochainDirectSum.complex (fun a : ℤ => (gradesTensor K X A B m a).complex), by sorry⟩

def gradedTensorSumInclusion (A : BoundedFiltered K X) (B : BoundedFiltered K Y) (m a : ℤ) :
    gradesTensor K X A B m a ⟶ gradedTensorSum K X A B m :=
  CochainDirectSum.inclusion (fun a : ℤ => (gradesTensor K X A B m a).complex) a

abbrev globalTensorGrade (A B : BoundedFiltered K X) (m : ℤ) :=
  (nativeGodementSectionsBoundedFunctor K X).obj (weightedGradedPlus (weightedTensor K X A B) m)

private def tensorPairToGrade (A B : BoundedFiltered K X) (m a : ℤ) :
    tensorPlus K X (weightedGradedPlus A a) (weightedGradedPlus B (m-a)) ⟶
      weightedGradedPlus (weightedTensor K X A B) m := by
  let V := weightedTensor K X A B
  let P := tensorPlus K X (weightedGradedPlus A a) (weightedGradedPlus B (m-a))
  let u : P ⟶ weightedGradedPlus V (a+(m-a)) :=
    ObjectProperty.homMk (tensorWeightGradedPair A B a (m-a))
  exact u ≫ eqToHom (congrArg (weightedGradedPlus V) (show a+(m-a)=m by omega))

def derivedGradedTensorPair (A B : BoundedFiltered K X) (m a : ℤ) :
    (hodgeSourceQuasiIso K).Q.obj (gradesTensor K X A B m a) ⟶
      (hodgeSourceQuasiIso K).Q.obj (globalTensorGrade K X A B m) :=
  derivedSectionsTensorComparison K X (weightedGradedPlus A a) (weightedGradedPlus B (m-a))
    (tensorGodementAugmentation_quasiIso_of_field X K _ _) ≫
      (hodgeSourceQuasiIso K).Q.map ((nativeGodementSectionsBoundedFunctor K X).map
        (tensorPairToGrade K X A B m a))

/-- Each weight Künneth isomorphism realizes the derived cup on
every indicated direct summand. -/
structure IsGradedGlobalTensor (A B : BoundedFiltered K X) where
  comparison : ∀ m : ℤ, (hodgeSourceQuasiIso K).Q.obj (gradedTensorSum K X A B m) ≅
    (hodgeSourceQuasiIso K).Q.obj (globalTensorGrade K X A B m)
  agreement : ∀ m a : ℤ,
    (hodgeSourceQuasiIso K).Q.map (gradedTensorSumInclusion K X A B m a) ≫ (comparison m).hom =
      derivedGradedTensorPair K X A B m a

private def filteredTotalPair (A B : NativeFilteredCochain ℂ) : NativeFilteredCochain ℂ := by
  let lo := Classical.choose A.boundedBelow
  let hi := Classical.choose B.boundedBelow
  letI : A.toBifiltered.complex.IsStrictlyGE lo := Classical.choose_spec A.boundedBelow
  letI : B.toBifiltered.complex.IsStrictlyGE hi := Classical.choose_spec B.boundedBelow
  let C := A.toBifiltered.tensor B.toBifiltered lo hi
  exact ⟨C.complex, by sorry, C.filtration, C.filtration_preserves⟩

private def sumWithFiltration {I : Type} [DecidableEq I]
    (C : I → NativeFilteredCochain ℂ) (underlying : BoundedCochain (ModuleCat ℂ))
    (h : underlying.complex = CochainDirectSum.complex (fun i => (C i).complex))
    (finiteTerms : ∀ n : ℤ, {i : I | ¬ IsZero ((C i).complex.X n)}.Finite) :
    NativeFilteredCochain ℂ := by
  let D := CochainDirectSum.complex (fun i => (C i).complex)
  have hB : ∃ n : ℤ, D.IsStrictlyGE n := by
    dsimp only [D]
    rw [← h]
    exact underlying.boundedBelow
  refine ⟨D, hB, fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun p => directSumSubspace (fun i => ((C i).filtration n).step p)
  · sorry
  · sorry
  · sorry

private def filteredGradePair (A : BoundedBifiltered ℂ X) (B : BoundedBifiltered ℂ Y) (m a : ℤ) :=
  filteredTotalPair (A.gradedSingleFilteredSheafComplex a).godementNative
    (B.gradedSingleFilteredSheafComplex (m-a)).godementNative

theorem gradedTensorSum_filtered_carrier (A : BoundedBifiltered ℂ X) (B : BoundedBifiltered ℂ Y) (m : ℤ) :
    (gradedTensorSum ℂ X A.weightFrontend B.weightFrontend m).complex =
      CochainDirectSum.complex (fun a : ℤ => (filteredGradePair X A B m a).complex) := by
  sorry

/-- The input weights are finite in each degree. Boundedness below
ensures that only finitely many weight pairs contribute to a fixed total degree. -/
private theorem filteredGradePair_finiteTerms (A : BoundedBifiltered ℂ X) (B : BoundedBifiltered ℂ Y)
    (m n : ℤ) : {a : ℤ | ¬ IsZero ((filteredGradePair X A B m a).complex.X n)}.Finite := by
  sorry

def filteredGradedTensorSum (A : BoundedBifiltered ℂ X) (B : BoundedBifiltered ℂ Y) (m : ℤ) :
    NativeFilteredCochain ℂ :=
  sumWithFiltration (filteredGradePair X A B m) (gradedTensorSum ℂ X A.weightFrontend B.weightFrontend m)
    (gradedTensorSum_filtered_carrier X A B m) (filteredGradePair_finiteTerms X A B m)

private def forgetFilteredDerivedToComplex :
    BoundedWeightedCochain ℂ ⥤ (hodgeSourceQuasiIso ℂ).Localization :=
  BoundedWeightedCochain.forget ⋙ (hodgeSourceQuasiIso ℂ).Q

private theorem forgetFilteredDerivedToComplex_inverts :
    hodgeFilteredQuasiIso.IsInvertedBy forgetFilteredDerivedToComplex := by
  sorry

def forgetComplexFilteredIso {C D : NativeFilteredCochain ℂ}
    (e : hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted C) ≅ hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted D)) :
    (hodgeSourceQuasiIso ℂ).Q.obj C.toBounded ≅ (hodgeSourceQuasiIso ℂ).Q.obj D.toBounded := by
  let F := forgetFilteredDerivedToComplex
  let hF := forgetFilteredDerivedToComplex_inverts
  let eF := Localization.fac F hF hodgeFilteredQuasiIso.Q
  exact (eF.app (hodgeAsWeighted C)).symm ≪≫
    (Localization.lift F hF hodgeFilteredQuasiIso.Q).mapIso e ≪≫ eF.app (hodgeAsWeighted D)

theorem filteredSum_underlying (A : BoundedBifiltered ℂ X) (B : BoundedBifiltered ℂ Y)
    (m : ℤ) : (filteredGradedTensorSum X A B m).toBounded =
      gradedTensorSum ℂ X A.weightFrontend B.weightFrontend m := by
  sorry

private theorem filteredTarget_underlying (A B : BoundedBifiltered ℂ X) (m : ℤ) :
    ((bifilteredTensor ℂ X A B).gradedSingleFilteredSheafComplex m).godementNative.toBounded =
      globalTensorGrade ℂ X A.weightFrontend B.weightFrontend m := by
  sorry

/-- A filtered lift of the weight Künneth comparison. This condition
is stronger than an unfiltered hypercohomology isomorphism. -/
structure IsFilteredGradedGlobalTensor (A B : BoundedBifiltered ℂ X)
    (G : IsGradedGlobalTensor ℂ X A.weightFrontend B.weightFrontend) where
  comparison : ∀ m : ℤ, hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted (filteredGradedTensorSum X A B m)) ≅
    hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted
      ((bifilteredTensor ℂ X A B).gradedSingleFilteredSheafComplex m).godementNative)
  agreement : ∀ m : ℤ,
    let Q := (hodgeSourceQuasiIso ℂ).Q
    Q.map (eqToHom (filteredSum_underlying X A B m)) ≫ (G.comparison m).hom =
      (forgetComplexFilteredIso (C := filteredGradedTensorSum X A B m)
        (D := ((bifilteredTensor ℂ X A B).gradedSingleFilteredSheafComplex m).godementNative)
        (comparison m)).hom ≫ Q.map (eqToHom (filteredTarget_underlying X A B m))

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
