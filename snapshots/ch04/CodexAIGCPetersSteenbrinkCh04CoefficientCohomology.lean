import CodexAIGCPetersSteenbrinkCh04Sec03Comparison
import CodexAIGCPetersSteenbrinkCh04Sec02Statements
import CodexAIGCSingleDegreeChainMap
import CodexAIGCOpenAnalyticAtlas
import CodexAIGCConstantCoefficientSplitting
import CodexAIGCSingleDegreeRetraction
import CodexAIGCSmoothNativePullback

/-! Genuine induced open complex-manifold structure and the actual scalar
cohomology comparison. Rational pullbacks/Gysin maps are uniquely characterized
by their complex de Rham realizations, not arbitrary linear-map data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

def openComplementAtlas {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Set (OpenPartialHomeomorph D.openComplement (Coordinates X)) :=
  {e | ∀ g : Chart X,
    AnalyticOnNhd ℂ (fun z => g.val (e.symm z).val)
      (e.target ∩ (fun z => (e.symm z).val) ⁻¹' g.val.source) ∧
    ∀ z ∈ e.target ∩ (fun z => (e.symm z).val) ⁻¹' g.val.source,
      Function.Bijective (fderiv ℂ (fun w => g.val (e.symm w).val) z)}

def openComplementManifold {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    AnalyticManifold where
  space := TopCat.of D.openComplement
  dimension := X.dimension
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := openComplementAtlas D
  covers := by
    exact CodexAIGC.OpenAnalyticAtlas.covers X D.openComplement
  analytic_transition := by
    exact CodexAIGC.OpenAnalyticAtlas.analytic_transition X D.openComplement
  maximal := by
    exact CodexAIGC.OpenAnalyticAtlas.maximal X D.openComplement

theorem openComplement_inclusion_holomorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    IsHolomorphicImmersion (openComplementManifold D) X D.inclusion := by
  constructor
  · intro e g
    exact (e.property g).1
  · intro x
    obtain ⟨e,he,hx⟩ := (openComplementManifold D).covers x
    obtain ⟨g,hg,hgx⟩ := X.covers x.val
    refine ⟨⟨e,he⟩,⟨g,hg⟩,hx,hgx,?_⟩
    change e ∈ CodexAIGC.OpenAnalyticAtlas.atlas X D.openComplement at he
    apply ((he ⟨g,hg⟩).2 (e x) ?_).1
    refine ⟨e.map_source hx,?_⟩
    change (e.symm (e x)).val ∈ g.source
    rw [e.left_inv hx]
    exact hgx

theorem exists_constantCoefficientComplex {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :
    ∃! u : constantComplex R T ⟶ (restrictComplex T f).obj (constantComplex S T),
      u.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
          constantCoefficient T f ≫
          (restrict T f).map
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv := by
  let F : ModuleSheaf S T ⥤ ModuleSheaf R T := restrict T f
  let C : CochainComplex (ModuleSheaf R T) ℤ := (restrictComplex T f).obj (constantComplex S T)
  letI : CochainComplex.IsStrictlyLE C 0 := by
    refine (CochainComplex.isStrictlyLE_iff C 0).2 ?_
    intro i hi
    exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (constantSheaf S T) i (by omega))
  exact CodexAIGC.SingleDegreeChainMap.exists_map (constantSheaf R T) C
    ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
      constantCoefficient T f ≫
        F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv)

def constantCoefficientComplex {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :=
  Classical.choose (exists_constantCoefficientComplex T f)

def ordinaryCoefficientComparison {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) (hf : f.Flat) (k : ℤ) :
    (ModuleCat.extendScalars f).obj (ordinaryCohomology R T k) ⟶ ordinaryCohomology S T k :=
  sourceLinearSheafHypercohomologyMate T f hf
    (.direct ⟨constantCoefficientComplex T f⟩) k

def ordinaryComplexification (T : TopCat) (k : ℤ) :
    ℂ ⊗[ℚ] (ordinaryCohomology ℚ T k) →ₗ[ℂ] ordinaryCohomology ℂ T k :=
  ((ordinaryCoefficientComparison T (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)) k).hom).comp
      (NativeScalarExtension.tensorEquiv (S := ℂ) (ordinaryCohomology ℚ T k)).symm.toLinearMap

def ordinaryRationalInclusion (T : TopCat) (k : ℤ) :
    ordinaryCohomology ℚ T k →ₗ[ℚ]
      (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).obj (ordinaryCohomology ℂ T k) :=
  (((ModuleCat.extendRestrictScalarsAdj (algebraMap ℚ ℂ)).unit.app
    (ordinaryCohomology ℚ T k)) ≫
    (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map
      (ordinaryCoefficientComparison T (algebraMap ℚ ℂ)
        (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)) k)).hom

theorem ordinaryRationalInclusion_injective (T : TopCat) (k : ℤ) :
    Function.Injective (ordinaryRationalInclusion T k) := by
  let f := algebraMap ℚ ℂ
  let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)
  let U := restrict T f
  let D := restrictPlus T f (constantPlus ℂ T)
  let u := constantCoefficientComplex T f
  obtain ⟨rho,hrho⟩ := CodexAIGC.ConstantCoefficientSplitting.exists_retraction T
  obtain ⟨r,hr⟩ := CodexAIGC.SingleDegreeRetraction.exists_retraction U
    (constantSheaf ℚ T) (constantSheaf ℂ T) (constantCoefficient T f) rho hrho u
      (Classical.choose_spec (exists_constantCoefficientComplex T f)).1
  let F := hypercohomologyComparisonFunctor T ℚ k
  let a := F.map (ObjectProperty.homMk u : constantPlus ℚ T ⟶ D)
  let b := F.map (ObjectProperty.homMk r : D ⟶ constantPlus ℚ T)
  have hab : a ≫ b = 𝟙 _ := by
    change F.map (ObjectProperty.homMk u : constantPlus ℚ T ⟶ D) ≫
      F.map (ObjectProperty.homMk r : D ⟶ constantPlus ℚ T) = _
    rw [← F.map_comp]
    have h : (ObjectProperty.homMk u : constantPlus ℚ T ⟶ D) ≫
        (ObjectProperty.homMk r : D ⟶ constantPlus ℚ T) = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      exact hr
    rw [h,F.map_id]
  have hleft : Function.LeftInverse b.hom a.hom := by
    intro x
    exact congrArg (fun m => m.hom x) hab
  let e := flatRestrictHypercohomologyIso T f hf (constantPlus ℂ T) k
  have hmate := ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).apply_symm_apply (a ≫ e.hom)
  rw [Adjunction.homEquiv_unit] at hmate
  have hinc : ordinaryRationalInclusion T k = (a ≫ e.hom).hom := by
    simp only [ordinaryRationalInclusion,ordinaryCoefficientComparison,
      sourceLinearSheafHypercohomologyMate,Comparison.PseudoMorphism.realize_direct]
    exact congrArg ModuleCat.Hom.hom hmate
  rw [hinc]
  exact e.toLinearEquiv.injective.comp hleft.injective

private theorem codex_rational_pullback_spec (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (k : ℕ) :
    ∀ x, ordinaryRationalInclusion X.space k ((CoefficientContinuousCore.pullback ℚ f k) x) =
      cohomologyPullbackComplex X Y f hf k (ordinaryRationalInclusion Y.space k x) := by
  have hn := CoefficientContinuousCore.adjoint_naturality (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)) f (k : ℤ)
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit] at hn
  have hn' : CoefficientContinuousCore.pullback ℚ f k ≫ ModuleCat.ofHom (ordinaryRationalInclusion X.space k) =
      ModuleCat.ofHom (ordinaryRationalInclusion Y.space k) ≫
        (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map (CoefficientContinuousCore.pullback ℂ f k) := hn
  intro x
  have hx := ConcreteCategory.congr_hom hn' x
  change ordinaryRationalInclusion X.space k ((CoefficientContinuousCore.pullback ℚ f k) x) =
    (CoefficientContinuousCore.pullback ℂ f k).hom (ordinaryRationalInclusion Y.space k x) at hx
  rw [SmoothNativePullback.complex_identification f hf k] at hx
  exact hx

theorem exists_cohomologyPullbackQ (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (k : ℕ) :
    ∃! u : ordinaryCohomology ℚ Y.space k →ₗ[ℚ] ordinaryCohomology ℚ X.space k,
      ∀ x, ordinaryRationalInclusion X.space k (u x) =
        cohomologyPullbackComplex X Y f hf k (ordinaryRationalInclusion Y.space k x) := by
  refine ⟨(CoefficientContinuousCore.pullback ℚ f k).hom, codex_rational_pullback_spec X Y f hf k, ?_⟩
  intro v hv
  apply LinearMap.ext
  intro x
  apply ordinaryRationalInclusion_injective X.space k
  exact (hv x).trans (codex_rational_pullback_spec X Y f hf k x).symm

def cohomologyPullbackQ (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (k : ℕ) :=
  Classical.choose (exists_cohomologyPullbackQ X Y f hf k)

/-- The uniquely characterized rational pullback is the actual continuous pullback. -/
theorem cohomologyPullbackQ_eq_continuous (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (k : ℕ) :
    cohomologyPullbackQ X Y f hf k = (CoefficientContinuousCore.pullback ℚ f k).hom :=
  ((Classical.choose_spec (exists_cohomologyPullbackQ X Y f hf k)).2 _
    (codex_rational_pullback_spec X Y f hf k)).symm

theorem exists_gysinQ (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicImmersion X Y f) (hclosed : Topology.IsClosedEmbedding f)
    (hd : X.dimension+1=Y.dimension ∨ IsEmpty X.space) (k : ℕ) :
    ∃! G : ordinaryCohomology ℚ X.space k →ₗ[ℚ] ordinaryCohomology ℚ Y.space (k+2),
      ∀ x, ordinaryRationalInclusion Y.space (k+2) (G x) =
        gysinComplex X Y f hf hclosed hd k (ordinaryRationalInclusion X.space k x) := by sorry

def gysinQ (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicImmersion X Y f) (hclosed : Topology.IsClosedEmbedding f)
    (hd : X.dimension+1=Y.dimension ∨ IsEmpty X.space) (k : ℕ) :=
  Classical.choose (exists_gysinQ X Y f hf hclosed hd k)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
