import CodexAIGCPetersSteenbrinkCh03Sec04SheafStatements
import CodexAIGCCoefficientDirectImage
import CodexAIGCGodementTotalPushAcyclic
import CodexAIGCPetersSteenbrinkCh03Sec03GodementStatements
import CodexAIGCGeneralMixedOriginalCohomology
import CodexAIGCNativeRestrictionGodementTotal
import CodexAIGCComparisonRetargetIso

/-! Lemma–Definition 3.25 with the two actual pushed comparison
zigzags, and the canonical comparison on hypercohomology. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves

open CategoryTheory CategoryTheory.Limits Comparison NativeModuleSheaves
open NativeSheafCoefficients NativeSheafFilteredComplexData

variable (K : Type) [CommRing K] {X Y : TopCat} (g : X ⟶ Y)

/-- The two existing termwise pushforward constructions agree by the
identity on each term. -/
def directImageTermwiseIso (C : CochainComplex (ModuleSheaf K X) ℤ) :
    Ch04.directImageComplex K g C ≅
      ((directImage K g).mapHomologicalComplex (.up ℤ)).obj C :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have h : i + 1 = j := hij
    subst j
    simp [Ch04.directImageComplex, CochainComplex.of.d]
    rfl)

def pushGodement : CochainComplex.Plus (ModuleSheaf K X) ⥤ CochainComplex.Plus (ModuleSheaf K Y) where
  obj C := ⟨((directImage K g).mapHomologicalComplex (.up ℤ)).obj
    ((nativeBoundedGodementTotalFunctor K X).obj C).obj, by
      change ∃ a, CochainComplex.IsStrictlyGE
        (((directImage K g).mapHomologicalComplex (.up ℤ)).obj
          ((nativeBoundedGodementTotalFunctor K X).obj C).obj) a
      obtain ⟨a, ha⟩ := ((nativeBoundedGodementTotalFunctor K X).obj C).property
      letI := ha
      exact ⟨a, inferInstance⟩⟩
  map f := ObjectProperty.homMk <| ((directImage K g).mapHomologicalComplex (.up ℤ)).map
    ((nativeBoundedGodementTotalFunctor K X).map f).hom
  map_id C := by
    apply ObjectProperty.hom_ext
    let F := (directImage K g).mapHomologicalComplex (.up ℤ)
    let G := nativeBoundedGodementTotalFunctor K X
    change F.map ((G.map (𝟙 C)).hom) = 𝟙 _
    rw [CategoryTheory.Functor.map_id G]
    exact CategoryTheory.Functor.map_id F _
  map_comp f h := by
    apply ObjectProperty.hom_ext
    let F := (directImage K g).mapHomologicalComplex (.up ℤ)
    let G := nativeBoundedGodementTotalFunctor K X
    change F.map ((G.map (f ≫ h)).hom) = F.map (G.map f).hom ≫ F.map (G.map h).hom
    rw [CategoryTheory.Functor.map_comp G]
    exact CategoryTheory.Functor.map_comp F _ _

theorem pushGodement_quasiIso {C D : CochainComplex.Plus (ModuleSheaf K X)}
    (f : C ⟶ D) (hf : QuasiIso f.hom) : QuasiIso ((pushGodement K g).map f).hom := by
  sorry

/-- Every pushed weight step is the image of the corresponding actual
Godement inclusion after direct image. -/
def pushGodementWeighted (C : BoundedFiltered K X) : BoundedFiltered K Y where
  complex := ((pushGodement K g).obj C.toPlus).obj
  boundedBelow := ((pushGodement K g).obj C.toPlus).property
  weight := {
    step := derivedImageStep K g C.toPlus ∘ C.weight.step
    monotone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

private def weightedMapOfFactors {C D : BoundedFiltered K Y} (u : C.complex ⟶ D.complex)
    (h : ∀ a : ℤ, (D.weight.step a).Factors ((C.weight.step a).arrow ≫ u)) : C ⟶ D where
  chainMap := u
  weightMap a := (D.weight.step a).factorThru ((C.weight.step a).arrow ≫ u) (h a)
  comm a := Subobject.factorThru_arrow _ _ (h a)

def pushGodementWeightedFunctor : BoundedFiltered K X ⥤ BoundedFiltered K Y where
  obj := pushGodementWeighted K g
  map u := weightedMapOfFactors K ((pushGodement K g).map (weightedPlusFunctor.map u)).hom
    (by sorry)
  map_id := by sorry
  map_comp := by sorry

theorem pushGodementWeighted_quasiIso {C D : BoundedFiltered K X}
    (f : C ⟶ D) (hf : FilteredQuasiIso K X f) :
    FilteredQuasiIso K Y ((pushGodementWeightedFunctor K g).map f) := by
  sorry

def pushGodementNative (C : BoundedBifiltered ℂ X) : BoundedBifiltered ℂ Y where
  complex := ((pushGodement ℂ g).obj C.weightFrontend.toPlus).obj
  boundedBelow := ((pushGodement ℂ g).obj C.weightFrontend.toPlus).property
  weight := (pushGodementWeighted ℂ g C.weightFrontend).weight
  hodge := {
    step := derivedImageStep ℂ g C.weightFrontend.toPlus ∘ C.hodge.step
    antitone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

theorem pushGodementNative_weight (C : BoundedBifiltered ℂ X) :
    (pushGodementNative g C).weightFrontend = pushGodementWeighted ℂ g C.weightFrontend := by
  rfl

section Scalar

variable {K} {S : Type} [CommRing S] (σ : K →+* S)

private def pushGodementRestrictionComplexIso (C : CochainComplex.Plus (ModuleSheaf S X)) :
    ((pushGodement K g).obj (restrictPlus X σ C)).obj ≅
      (restrictPlus Y σ ((pushGodement S g).obj C)).obj := by
  let e := ((directImage K g).mapHomologicalComplex (.up ℤ)).mapIso
    (restrictGodementTotalIso X σ C.obj).symm
  refine e ≪≫ HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  intro i j hij
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

def pushGodementRestrictionIso (C : CochainComplex.Plus (ModuleSheaf S X)) :
    (pushGodement K g).obj (restrictPlus X σ C) ≅
      restrictPlus Y σ ((pushGodement S g).obj C) where
  hom := ObjectProperty.homMk (pushGodementRestrictionComplexIso g σ C).hom
  inv := ObjectProperty.homMk (pushGodementRestrictionComplexIso g σ C).inv
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    exact (pushGodementRestrictionComplexIso g σ C).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    exact (pushGodementRestrictionComplexIso g σ C).inv_hom_id

def pushGodementWeightedRestrictionIso (C : BoundedFiltered S X) :
    pushGodementWeighted K g (C.restrictCoefficients σ) ≅
      (pushGodementWeighted S g C).restrictCoefficients σ where
  hom := weightedMapOfFactors K (pushGodementRestrictionComplexIso g σ C.toPlus).hom
    (by sorry)
  inv := weightedMapOfFactors K (pushGodementRestrictionComplexIso g σ C.toPlus).inv
    (by sorry)
  hom_inv_id := by
    apply WeightedMap.ext
    exact (pushGodementRestrictionComplexIso g σ C.toPlus).hom_inv_id
  inv_hom_id := by
    apply WeightedMap.ext
    exact (pushGodementRestrictionComplexIso g σ C.toPlus).inv_hom_id

local instance filteredQuasiIso_respectsIso :
    MorphismProperty.RespectsIso (C := BoundedFiltered K Y) (@FilteredQuasiIso K _ Y) := by
  apply MorphismProperty.RespectsIso.mk
  · intro A B D e f hf a
    let F := gradedFunctor K Y a
    change QuasiIso (F.map (e.hom ≫ f))
    letI : QuasiIso (F.map f) := hf a
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  · intro A B D e f hf a
    let F := gradedFunctor K Y a
    change QuasiIso (F.map (f ≫ e.hom))
    letI : QuasiIso (F.map f) := hf a
    rw [CategoryTheory.Functor.map_comp]
    infer_instance

def pushGodementComparison {A : CochainComplex.Plus (ModuleSheaf K X)}
    {B : CochainComplex.Plus (ModuleSheaf S X)} (p : SourceLinearSheafComparison X σ A B) :
    SourceLinearSheafComparison Y σ ((pushGodement K g).obj A) ((pushGodement S g).obj B) :=
  (p.map (pushGodement K g) (pushGodement_quasiIso K g)).retargetIso
    (pushGodementRestrictionIso g σ B)

def pushGodementWeightedComparison {A : BoundedFiltered K X} {B : BoundedFiltered S X}
    (p : SourceLinearWeightedSheafComparison σ A B) :
    SourceLinearWeightedSheafComparison σ (pushGodementWeighted K g A) (pushGodementWeighted S g B) :=
  (p.map (pushGodementWeightedFunctor K g) (pushGodementWeighted_quasiIso K g)).retargetIso
    (pushGodementWeightedRestrictionIso g σ B)

end Scalar

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R

/-- The mixed Hodge structure on the three pushed Godement complexes
uses the actual pushed comparison zigzags. -/
def lemma_definition_3_25_directImage (A : NativeGeneralSheafMixedHodgeComplex R X) :
    NativeGeneralSheafMixedHodgeComplex R Y where
  source := (pushGodement R g).obj A.source
  rationalized := pushGodementWeighted L g A.rationalized
  native := pushGodementNative g A.native
  firstComparison := pushGodementComparison g (algebraMap R L) A.firstComparison
  firstComparison_sheaf_iso := by sorry
  secondComparison := pushGodementWeightedComparison g (algebraMap L ℂ) A.secondComparison
  secondComparison_graded_sheaf_iso := by sorry
  cohomology_finite := by sorry
  graded_comparison_induced_structure := by sorry
  graded_cohomology_finite := by sorry
  graded_differential_strict := by sorry
  graded_cohomology_pure := by sorry

private theorem pushGodement_acyclic (A : CochainComplex.Plus (ModuleSheaf K X)) (i : ℤ) :
    NativeGlobalSectionsAcyclic K Y (((pushGodement K g).obj A).obj.X i) := by
  obtain ⟨a, ha⟩ := A.property
  letI := ha
  exact CodexAIGC.GodementTotalPushAcyclic.totalTerm_acyclic K g A.obj a i

/-- The underlying isomorphism in 3.25 comes from the actual
whole-section identification and the acyclic Godement representatives. -/
def directImageGlobalComparison (A : CochainComplex.Plus (ModuleSheaf K X)) (n : ℤ) :
    (hypercohomologyComparisonFunctor X K n).obj A ≅
      (hypercohomologyComparisonFunctor Y K n).obj ((pushGodement K g).obj A) :=
  let C := ((nativeBoundedGodementTotalFunctor K X).obj A).obj
  let G := (nativeGlobalSections K Y).mapHomologicalComplex (.up ℤ)
  nativeGodementHypercohomologyComputedIso K X A n ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat K) (.up ℤ) n).mapIso
      ((Ch04.globalPushforwardComplexIso K g C).symm ≪≫
        G.mapIso (directImageTermwiseIso K g C))) ≪≫
    (nativeAcyclicHypercohomologyComputedIso K Y _ (pushGodement_acyclic K g A) n).symm

theorem lemma_definition_3_25_mixedIso (A : NativeGeneralSheafMixedHodgeComplex R X) (n : ℤ) :
    let B := lemma_definition_3_25_directImage g A
    let M := Sec03_03.godementMixedHodgeComplex R X A
    let N := Sec03_03.godementMixedHodgeComplex R Y B
    letI := M.cohomology_finite n
    letI := N.cohomology_finite n
    let e := (nativeGodementHypercohomologyComputedIso R X A.source n).symm ≪≫
      directImageGlobalComparison R g A.source n ≪≫ nativeGodementHypercohomologyComputedIso R Y B.source n
    ∃ i : RationalizedCoefficientMixedHodgeMorphism (M.cohomologyMixed n) (N.cohomologyMixed n),
      ∃ j : RationalizedCoefficientMixedHodgeMorphism (N.cohomologyMixed n) (M.cohomologyMixed n),
        i.linear = e.hom.hom ∧ j.linear = e.inv.hom := by
  sorry

/-- The same cohomology comparison on the sheaf realizations used by
the cone sequence of Theorem 3.22. -/
theorem lemma_definition_3_25_sheafMixedIso
    (A : NativeGeneralSheafMixedHodgeComplex R X)
    (MX : Sec03_03.SheafCohomologyMHSRealization R X)
    (MY : Sec03_03.SheafCohomologyMHSRealization R Y) (n : ℤ) :
    let B := lemma_definition_3_25_directImage g A
    letI := A.cohomology_finite n
    letI := B.cohomology_finite n
    let e := directImageGlobalComparison R g A.source n
    ∃ i : RationalizedCoefficientMixedHodgeMorphism (MX.object A n) (MY.object B n),
      ∃ j : RationalizedCoefficientMixedHodgeMorphism (MY.object B n) (MX.object A n),
        i.linear = e.hom.hom ∧ j.linear = e.inv.hom := by
  sorry

/-- Invariance under direct image identifies the two actual alternating
Hodge classes term by term. -/
theorem hodgeGrothendieckEuler_directImage
    (A : NativeGeneralSheafMixedHodgeComplex R X)
    (MX : Sec03_03.SheafCohomologyMHSRealization R X)
    (MY : Sec03_03.SheafCohomologyMHSRealization R Y) (degrees : Finset ℤ) :
    let B := lemma_definition_3_25_directImage g A
    hodgeGrothendieckEuler B (MY.object B) degrees =
      hodgeGrothendieckEuler A (MX.object A) degrees := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves
