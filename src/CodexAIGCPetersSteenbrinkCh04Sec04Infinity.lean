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
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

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
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : Mono (koszulToInfinity D p) := by sorry

def koszulPhiCocone {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Cocone (koszulDiagram D) where
  pt := (restrictComplex X.space (algebraMap ℚ ℂ)).obj (logarithmicDeRham D)
  ι := {
    app := koszulPhi D
    naturality := by sorry }

def koszulInfinityPhi {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    koszulInfinity D ⟶
      (restrictComplex X.space (algebraMap ℚ ℂ)).obj (logarithmicDeRham D) :=
  colimit.desc (koszulDiagram D) (koszulPhiCocone D)

def generalLogarithmic {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    GeneralFilteredComplex ℂ X.space :=
  (nativeGeneralFilteredFunctor ℂ X.space).obj (logBifiltered D).weightFrontend

theorem exists_koszulInfinityPhiFiltered {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! u : koszulInfinityFiltered D ⟶
      generalRestricted (algebraMap ℚ ℂ) (generalLogarithmic D),
      u.chainMap = koszulInfinityPhi D := by sorry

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

/-- Corollary 4.16, graded quasi-isomorphisms for every integer weight. -/
theorem corollary_4_16 {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    generalFilteredQuasiIso ℂ X.space (koszulInfinityPhiComplexified D) := by sorry

theorem corollary_4_16_underlying {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    QuasiIso (koszulInfinityPhiComplexified D).chainMap := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
