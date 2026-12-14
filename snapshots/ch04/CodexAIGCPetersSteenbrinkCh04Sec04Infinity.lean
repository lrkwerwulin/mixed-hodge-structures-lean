import CodexAIGCKoszulInfinityStageBridges
import CodexAIGCExhaustiveSheafFilteredQuasiIso
import CodexAIGCGeneralWeightExhaustive
import CodexAIGCCanonicalTruncationComparison
import CodexAIGCKoszulTransitionComparison
import CodexAIGCKoszulRestrictedWeightFactor
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import CodexAIGCPetersSteenbrinkCh04Sec04Koszul
import CodexAIGCPetersSteenbrinkCh04GeneralFilteredComplexes
import CodexAIGCSequentialIteration
import CodexAIGCComplexColimitBounds
import CodexAIGCColimitImageExhaustive

/-! The actual filtered colimit K_infinity and Corollary 4.16.
There is no finite-in-each-degree upper weight bound imposed on K_infinity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients ExactFunctorFiltrations

def koszulIterate {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∀ n : ℕ, koszulComplex D p ⟶ koszulComplex D (p+n)
  | 0 => 𝟙 _
  | n+1 => koszulIterate D p n ≫ koszulTransition D (p+n)

def koszulDiagram {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    ℕ ⥤ Complex ℚ X.space where
  obj := koszulComplex D
  map {p q} u := koszulIterate D p (q-p) ≫
    eqToHom (congrArg (koszulComplex D) (Nat.add_sub_of_le (leOfHom u)))
  map_id := by
    intro p
    exact CodexAIGC.SequentialIteration.map_id (koszulTransition D) (koszulIterate D)
      (fun _ => rfl) (fun _ _ => rfl) p
  map_comp := by
    intro p q r u v
    exact CodexAIGC.SequentialIteration.map_comp (koszulTransition D) (koszulIterate D)
      (fun _ => rfl) (fun _ _ => rfl) p q r (leOfHom u) (leOfHom v)

def koszulInfinity {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Complex ℚ X.space :=
  colimit (koszulDiagram D)

def koszulToInfinity {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    koszulComplex D p ⟶ koszulInfinity D :=
  colimit.ι (koszulDiagram D) p

theorem koszulInfinity_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (koszulInfinity D).IsStrictlyGE n := by
  refine ⟨0, CodexAIGC.ComplexColimitBounds.bounded (koszulDiagram D) 0 ?_⟩
  intro p
  exact inferInstanceAs (CochainComplex.IsStrictlyGE
    ((koszulModel D p).complex.extend ComplexShape.embeddingUpNat) 0)

def koszulInfinityPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℚ X.space) :=
  ⟨koszulInfinity D,koszulInfinity_bounded D⟩

def koszulInfinityWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    GeneralWeight (koszulInfinity D) where
  step m := if m < 0 then imageSubobject (0 : koszulInfinity D ⟶ koszulInfinity D)
    else imageSubobject (koszulToInfinity D m.toNat)
  monotone := CodexAIGC.ComplexColimitBounds.image_filtration_monotone (koszulDiagram D)

def koszulInfinityFiltered {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    GeneralFilteredComplex ℚ X.space :=
  ⟨koszulInfinity D,koszulInfinity_bounded D,koszulInfinityWeight D⟩

theorem koszulInfinityWeight_exhaustive {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : (koszulInfinityWeight D).Exhaustive := by
  let F := koszulDiagram D
  let W := koszulInfinityWeight D
  let p : W.diagram ⟶ (Functor.const ℤ).obj (colimit F) := W.cocone.ι
  letI (m : ℤ) : Mono (p.app m) := by
    dsimp only [p,GeneralWeight.cocone]
    infer_instance
  have hw (n : ℕ) : W.step (n : ℤ) = imageSubobject (colimit.ι F n) := by
    simp [W,koszulInfinityWeight,koszulToInfinity,F]
  let j (n : ℕ) := Subobject.isoOfEq (imageSubobject (colimit.ι F n)) (W.step (n : ℤ)) (hw n).symm
  let e (n : ℕ) : F.obj n ⟶ W.diagram.obj (n : ℤ) :=
    factorThruImageSubobject (colimit.ι F n) ≫ (j n).hom
  letI (n : ℕ) : Epi (e n) := by
    dsimp only [e]
    infer_instance
  have he (n : ℕ) : e n ≫ p.app (n : ℤ) = colimit.ι F n := by
    dsimp only [e,p,GeneralWeight.cocone,j,Subobject.isoOfEq]
    rw [Category.assoc,Subobject.ofLE_arrow]
    exact imageSubobject_arrow_comp _
  exact ⟨CodexAIGC.ColimitImageExhaustive.isColimit F W.diagram p e he⟩

theorem koszulToInfinity_mono {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : Mono (koszulToInfinity D p) := by
  let F := koszulDiagram D
  have hI (q n : ℕ) : Mono (koszulIterate D q n) := by
    induction n with
    | zero => change Mono (𝟙 (koszulComplex D q)); infer_instance
    | succ n ih =>
      letI := ih
      letI := koszulTransition_mono D (q+n)
      change Mono (koszulIterate D q n ≫ koszulTransition D (q+n))
      infer_instance
  letI (i j : ℕ) (f : i ⟶ j) : Mono (F.map f) := by
    letI := hI i (j-i)
    change Mono (koszulIterate D i (j-i) ≫
      eqToHom (congrArg (koszulComplex D) (Nat.add_sub_of_le (leOfHom f))))
    infer_instance
  apply HomologicalComplex.mono_of_mono_f
  intro n
  let E := HomologicalComplex.eval (ModuleSheaf ℚ X.space) (.up ℤ) n
  letI (i j : ℕ) (f : i ⟶ j) : Mono ((F ⋙ E).map f) := by
    change Mono (E.map (F.map f))
    infer_instance
  letI : Mono (colimit.ι (F ⋙ E) p) :=
    (colimit.isColimit (F ⋙ E)).mono_ι_app_of_isFiltered p
  have h : (koszulToInfinity D p).f n ≫ (preservesColimitIso E F).hom =
      colimit.ι (F ⋙ E) p := ι_preservesColimitIso_hom E F p
  exact mono_of_mono_fac h


def koszulPhiCocone {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Cocone (koszulDiagram D) where
  pt := (restrictComplex X.space (algebraMap ℚ ℂ)).obj (logarithmicDeRham D)
  ι := NatTrans.ofSequence (koszulPhi D) (by
    intro n
    have h := CodexAIGC.SequentialIteration.cast_eq (koszulTransition D) (koszulIterate D)
      (fun _ => rfl) (fun _ _ => rfl) n (n+1) (Nat.le_add_right n 1)
    change (koszulIterate D n ((n+1)-n) ≫
      eqToHom (congrArg (koszulComplex D) (Nat.add_sub_of_le (Nat.le_add_right n 1)))) ≫
        koszulPhi D (n+1) = koszulPhi D n ≫ 𝟙 _
    rw [h, Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
    exact CodexAIGC.KoszulTransitionComparison.comm D n)

def koszulInfinityPhi {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    koszulInfinity D ⟶
      (restrictComplex X.space (algebraMap ℚ ℂ)).obj (logarithmicDeRham D) :=
  colimit.desc (koszulDiagram D) (koszulPhiCocone D)

def generalLogarithmic {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    GeneralFilteredComplex ℂ X.space :=
  (nativeGeneralFilteredFunctor ℂ X.space).obj (logBifiltered D).weightFrontend

private theorem koszulRestrictedStage {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    ∃ u : koszulComplex D p ⟶
      ((generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D)).weight.step p : Complex ℚ X.space),
      u ≫ ((generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D)).weight.step p).arrow =
        koszulPhi D p := by
  let R := restrictComplex X.space (algebraMap ℚ ℂ)
  let W := (logWeight D).step p
  let j := mappedSubobjectIso R W
  obtain ⟨g, hg, _⟩ := CodexAIGC.KoszulWeightFactor.exists_restricted_factor D p (koszulPhi D p)
  refine ⟨g ≫ j.inv, ?_⟩
  change (g ≫ j.inv) ≫ (mappedSubobject R W).arrow = koszulPhi D p
  rw [Category.assoc, mappedSubobjectIso_inv_arrow, hg]

private theorem koszulImageZeroArrow {X : AnalyticManifold} (A : Complex ℚ X.space) :
    (imageSubobject (0 : A ⟶ A)).arrow = 0 := by
  apply (cancel_epi (factorThruImageSubobject (0 : A ⟶ A))).mp
  rw [imageSubobject_arrow_comp, comp_zero]

private theorem koszulRestrictedWeightLift {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    ∃ u : ((koszulInfinityFiltered D).weight.step m : Complex ℚ X.space) ⟶
        ((generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D)).weight.step m : Complex ℚ X.space),
      u ≫ ((generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D)).weight.step m).arrow =
        ((koszulInfinityFiltered D).weight.step m).arrow ≫ koszulInfinityPhi D := by
  let C := koszulInfinityFiltered D
  let E := generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D)
  change ∃ u : (C.weight.step m : Complex ℚ X.space) ⟶ (E.weight.step m : Complex ℚ X.space),
    u ≫ (E.weight.step m).arrow = (C.weight.step m).arrow ≫ koszulInfinityPhi D
  by_cases hm : m < 0
  · refine ⟨0, ?_⟩
    have hzero : (C.weight.step m).arrow = 0 := by
      have he : C.weight.step m = imageSubobject (0 : C.complex ⟶ C.complex) := by
        change (if m < 0 then imageSubobject (0 : C.complex ⟶ C.complex)
          else imageSubobject (koszulToInfinity D m.toNat)) = _
        exact if_pos hm
      exact (congrArg (fun W : Subobject C.complex => W.arrow = 0) he).mpr (koszulImageZeroArrow _)
    rw [hzero, zero_comp, zero_comp]
  · lift m to ℕ using (by omega : 0 ≤ m) with n hn
    subst m
    let a := koszulToInfinity D n
    have hW : C.weight.step (n : ℤ) = imageSubobject a := by
      simp [C, koszulInfinityFiltered, koszulInfinityWeight, a]
    let j := Subobject.isoOfEq (imageSubobject a) (C.weight.step (n : ℤ)) hW.symm
    let i : koszulComplex D n ⟶ (C.weight.step (n : ℤ) : Complex ℚ X.space) :=
      factorThruImageSubobject a ≫ j.hom
    have hi : i ≫ (C.weight.step (n : ℤ)).arrow = a := by
      dsimp only [i, j, Subobject.isoOfEq]
      rw [Category.assoc, Subobject.ofLE_arrow]
      exact imageSubobject_arrow_comp _
    haveI : Mono a := koszulToInfinity_mono D n
    haveI : Mono i := mono_of_mono_fac hi
    haveI : Epi i := inferInstanceAs (Epi (factorThruImageSubobject a ≫ j.hom))
    haveI : IsIso i := isIso_of_mono_of_epi i
    obtain ⟨g, hg⟩ := koszulRestrictedStage D n
    refine ⟨inv i ≫ g, ?_⟩
    apply (cancel_epi i).mp
    have hφ : a ≫ koszulInfinityPhi D = koszulPhi D n :=
      colimit.ι_desc (koszulPhiCocone D) n
    rw [← Category.assoc i, IsIso.hom_inv_id_assoc, hg, ← Category.assoc, hi, hφ]


theorem exists_koszulInfinityPhiFiltered {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! u : koszulInfinityFiltered D ⟶
      generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D),
      u.chainMap = koszulInfinityPhi D := by
  let u : koszulInfinityFiltered D ⟶ generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D) := {
    chainMap := koszulInfinityPhi D
    weightMap m := Classical.choose (koszulRestrictedWeightLift D m)
    comm m := Classical.choose_spec (koszulRestrictedWeightLift D m) }
  refine ⟨u, rfl, ?_⟩
  intro v hv
  exact GeneralFilteredMap.ext hv

def koszulInfinityPhiFiltered {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_koszulInfinityPhiFiltered D)

theorem exists_generalScalarMate {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) (hf : f.Flat)
    {C : GeneralFilteredComplex R T} {E : GeneralFilteredComplex S T}
    (g : C ⟶ generalRestricted f E) :
    ∃! u : generalExtended f hf C ⟶ E,
      u.chainMap = (extendComplex T f).map g.chainMap ≫
        complexCounit T f E.complex := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  let G := restrictComplex T f
  letI : F.PreservesMonomorphisms := by
    dsimp only [F,extendComplex]
    infer_instance
  have hn (m : ℤ) : complexCounit T f (E.weight.step m : Complex S T) ≫
      (E.weight.step m).arrow =
        F.map (G.map (E.weight.step m).arrow) ≫ complexCounit T f E.complex := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact (counit_naturality T f ((E.weight.step m).arrow.f n)).symm
  have hm (m : ℤ) :
      (g.weightMap m ≫ (ExactFunctorFiltrations.mappedSubobjectIso G (E.weight.step m)).hom) ≫
          G.map (E.weight.step m).arrow = (C.weight.step m).arrow ≫ g.chainMap := by
    rw [Category.assoc,ExactFunctorFiltrations.mappedSubobjectIso_hom_arrow]
    exact g.comm m
  let u : generalExtended f hf C ⟶ E := {
    chainMap := F.map g.chainMap ≫ complexCounit T f E.complex
    weightMap m := (ExactFunctorFiltrations.mappedSubobjectIso F (C.weight.step m)).hom ≫
      F.map (g.weightMap m ≫ (ExactFunctorFiltrations.mappedSubobjectIso G (E.weight.step m)).hom) ≫
        complexCounit T f (E.weight.step m : Complex S T)
    comm m := by
      dsimp only [generalExtended]
      rw [Category.assoc,Category.assoc,hn m]
      calc
        _ = (ExactFunctorFiltrations.mappedSubobjectIso F (C.weight.step m)).hom ≫
            F.map ((g.weightMap m ≫ (ExactFunctorFiltrations.mappedSubobjectIso G (E.weight.step m)).hom) ≫
              G.map (E.weight.step m).arrow) ≫ complexCounit T f E.complex := by
          simp only [F.map_comp,Category.assoc]
        _ = (ExactFunctorFiltrations.mappedSubobjectIso F (C.weight.step m)).hom ≫
            F.map ((C.weight.step m).arrow ≫ g.chainMap) ≫ complexCounit T f E.complex := by rw [hm m]
        _ = _ := by
          simp only [F.map_comp,← Category.assoc,ExactFunctorFiltrations.mappedSubobjectIso_hom_arrow]
          rfl }
  refine ⟨u,rfl,?_⟩
  intro v hv
  apply GeneralFilteredMap.ext
  exact hv

def generalScalarMate {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) (hf : f.Flat)
    {C : GeneralFilteredComplex R T} {E : GeneralFilteredComplex S T}
    (g : C ⟶ generalRestricted f E) :=
  Classical.choose (exists_generalScalarMate f hf g)

def koszulInfinityPhiComplexified {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    generalExtended (algebraMap ℚ ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
      (koszulInfinityFiltered D) ⟶ generalLogarithmic D :=
  generalScalarMate (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
    (koszulInfinityPhiFiltered D)

private theorem koszulInfinityWeightMap_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    QuasiIso ((koszulInfinityPhiComplexified D).weightMap m) := by
  let f := algebraMap ℚ ℂ
  let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)
  let F := extendComplex X.space f
  let C := koszulInfinityFiltered D
  let E := generalLogarithmic D
  let A := generalExtended f hf C
  let g : A ⟶ E := koszulInfinityPhiComplexified D
  change QuasiIso (g.weightMap m)
  by_cases hm : m < 0
  · have hz : IsZero (C.weight.step m : Complex ℚ X.space) := by
      have he : C.weight.step m = imageSubobject (0 : C.complex ⟶ C.complex) := by
        change (if m < 0 then imageSubobject (0 : C.complex ⟶ C.complex)
          else imageSubobject (koszulToInfinity D m.toNat)) = _
        exact if_pos hm
      have harrow : (C.weight.step m).arrow = 0 :=
        (congrArg (fun W : Subobject C.complex => W.arrow = 0) he).mpr imageSubobject_zero_arrow
      apply (IsZero.iff_id_eq_zero _).2
      apply (cancel_mono (C.weight.step m).arrow).mp
      rw [Category.id_comp, zero_comp, harrow]
    apply (quasiIso_iff (g.weightMap m)).2
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap (g.weightMap m) n).2
    have hA := ((A.weight.step m : Complex ℂ X.space).sc n).isZero_homology_of_isZero_X₂
      (GeneralWeightExhaustive.extended_term_zero f hf C m n
        ((HomologicalComplex.eval (ModuleSheaf ℚ X.space) (.up ℤ) n).map_isZero hz))
    have hE := ((E.weight.step m : Complex ℂ X.space).sc n).isZero_homology_of_isZero_X₂
      (LogWeightNegativeZero.term_zero D m hm n)
    exact isIso_of_source_target_iso_zero _ hA.isoZero hE.isoZero
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    let k := koszulToInfinity D p
    letI : Mono k := koszulToInfinity_mono D p
    have hW : C.weight.step (p : ℤ) = imageSubobject k := by
      simp [C,k,koszulInfinityFiltered,koszulInfinityWeight]
    have hchain : g.chainMap = F.map (koszulInfinityPhi D) ≫
        complexCounit X.space f (logarithmicDeRham D) := by
      have hMate : g.chainMap = F.map (koszulInfinityPhiFiltered D).chainMap ≫
          complexCounit X.space f (logarithmicDeRham D) :=
        (Classical.choose_spec (exists_generalScalarMate f hf (koszulInfinityPhiFiltered D))).1
      have hPhi : (koszulInfinityPhiFiltered D).chainMap = koszulInfinityPhi D :=
        (Classical.choose_spec (exists_koszulInfinityPhiFiltered D)).1
      exact hMate.trans (congrArg
        (fun a : C.complex ⟶ (restrictComplex X.space f).obj (logarithmicDeRham D) =>
          F.map a ≫ complexCounit X.space f (logarithmicDeRham D)) hPhi)
    have hι : k ≫ koszulInfinityPhi D = koszulPhi D p :=
      colimit.ι_desc (koszulPhiCocone D) p
    have hcomm : F.map k ≫ g.chainMap =
        koszulPhiWeight D p ≫ (E.weight.step (p : ℤ)).arrow := by
      rw [hchain, ← Category.assoc, ← F.map_comp, hι]
      exact (Classical.choose_spec (exists_koszulPhiWeight D p)).1.symm
    exact ImageStageQuasiIso.weightMap_quasiIso f hf C E g (p : ℤ) k hW
      (koszulPhiWeight D p) (theorem_4_15 D p) hcomm

/-- Corollary 4.16, graded quasi-isomorphisms for every integer weight. -/
theorem corollary_4_16 {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    generalFilteredQuasiIso ℂ X.space (koszulInfinityPhiComplexified D) := by
  let g := koszulInfinityPhiComplexified D
  let C := generalExtended (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)) (koszulInfinityFiltered D)
  let E := generalLogarithmic D
  intro m
  have hstep (a : ℤ) : QuasiIso (g.weightMap a) := koszulInfinityWeightMap_quasiIso D a
  letI : Mono (C.weight.gradedInclusion m) := by
    dsimp [GeneralWeight.gradedInclusion]
    infer_instance
  letI : Mono (E.weight.gradedInclusion m) := by
    dsimp [GeneralWeight.gradedInclusion]
    infer_instance
  have hsq {A B : GeneralFilteredComplex ℂ X.space} (t : A ⟶ B) (a : ℤ) :
      t.weightMap (a-1) ≫ B.weight.gradedInclusion a =
        A.weight.gradedInclusion a ≫ t.weightMap a := by
    apply (cancel_mono (B.weight.step a).arrow).mp
    dsimp only [GeneralWeight.gradedInclusion]
    rw [Category.assoc, Subobject.ofLE_arrow, t.comm (a-1), Category.assoc,
      t.comm a, ← Category.assoc, Subobject.ofLE_arrow]
  have hproj {A B : GeneralFilteredComplex ℂ X.space} (t : A ⟶ B) (a : ℤ) :
      t.weightMap a ≫ cokernel.π (B.weight.gradedInclusion a) =
        cokernel.π (A.weight.gradedInclusion a) ≫ t.gradedMap a := by
    simp [GeneralFilteredMap.gradedMap, cokernel.map]
  exact CodexAIGC.CanonicalTruncationComparison.quotient_map_quasiIso
    (C.weight.gradedInclusion m) (E.weight.gradedInclusion m)
    (g.weightMap (m-1)) (g.weightMap m) (g.gradedMap m) (hsq g m).symm
    (hproj g m) (hstep (m-1)) (hstep m)

theorem corollary_4_16_underlying {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    QuasiIso (koszulInfinityPhiComplexified D).chainMap := by
  let f := algebraMap ℚ ℂ
  let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)
  let C := koszulInfinityFiltered D
  let E := (logBifiltered D).weightFrontend
  have hz : IsZero (C.weight.step (-1) : Complex ℚ X.space) := by
    have he : C.weight.step (-1) = imageSubobject (0 : C.complex ⟶ C.complex) := by
      change (if (-1 : ℤ) < 0 then imageSubobject (0 : C.complex ⟶ C.complex)
        else imageSubobject (koszulToInfinity D (-1 : ℤ).toNat)) = _
      exact if_pos (by omega)
    have harrow : (C.weight.step (-1)).arrow = 0 :=
      (congrArg (fun W : Subobject C.complex => W.arrow = 0) he).mpr imageSubobject_zero_arrow
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_mono (C.weight.step (-1)).arrow).mp
    rw [Category.id_comp, zero_comp, harrow]
  have hC : ExhaustiveSheafFilteredQuasiIso.LowerBounded ℚ X.space C.weight := by
    intro n
    exact ⟨-1, (HomologicalComplex.eval (ModuleSheaf ℚ X.space) (.up ℤ) n).map_isZero hz⟩
  exact ExhaustiveSheafFilteredQuasiIso.quasiIso_of_graded ℂ X.space
    (GeneralWeightExhaustive.extended_lower f hf C hC)
    (GeneralWeightExhaustive.native_lower E)
    (GeneralWeightExhaustive.extended_exhaustive f hf C (koszulInfinityWeight_exhaustive D))
    (GeneralWeightExhaustive.native_exhaustive E)
    (koszulInfinityPhiComplexified D) (corollary_4_16 D)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exists_koszulInfinityPhiFiltered

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.corollary_4_16
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.corollary_4_16_underlying
