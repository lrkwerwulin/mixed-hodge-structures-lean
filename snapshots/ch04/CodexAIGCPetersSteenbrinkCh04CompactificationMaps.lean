import CodexAIGCLogarithmicPullbackComplex
import CodexAIGCLogarithmicPullbackSections
import CodexAIGCPetersSteenbrinkCh04MainComparison
import CodexAIGCNativeGodementHypercohomologyComputation
import CodexAIGCGodementTotalPushAcyclic

/-!
The last clause of IV.18 for ANY extension to good compactifications.
A source boundary component can map into the target interior, so equality
of inverse-image boundary supports is too strong here.  Only containment
is required.  The logarithmic pullback and its native MHC lift are fixed
on actual sections and on the original W/F filtrations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

structure BoundaryCompatibleLogPairMap {U V : SmoothVariety}
    (C : GoodCompactification U) (E : GoodCompactification V) where
  map : E.ambient.analytic.space ⟶ C.ambient.analytic.space
  holomorphic : IsHolomorphicMap E.ambient.analytic C.ambient.analytic map
  boundary : map ⁻¹' C.divisor.analytic.support ⊆ E.divisor.analytic.support

def CompactLogPairMap.toBoundaryCompatible {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :
    BoundaryCompatibleLogPairMap C E :=
  ⟨P.map, P.holomorphic, P.boundary.le⟩

def BoundaryCompatibleLogPairMap.openMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) :
    TopCat.of E.divisor.analytic.openComplement ⟶ TopCat.of C.divisor.analytic.openComplement :=
  TopCat.ofHom ⟨fun y => ⟨P.map y.val, fun h => y.property (P.boundary h)⟩, by fun_prop⟩

def BoundaryLogPullbackLaw {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (L : LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
      LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p) : Prop :=
  ∀ a (e : Chart E.ambient.analytic) (g : Chart C.ambient.analytic)
    (y : E.ambient.analytic.space),
    y ∈ Opens.comap P.map.hom O → y ∈ E.divisor.analytic.openComplement →
    y ∈ e.val.source → P.map y ∈ g.val.source →
    ∀ v : Fin p → Coordinates E.ambient.analytic,
      (L a).val.val e (e.val y) v =
        a.val.val g (g.val (P.map y))
          (fun j => fderiv ℂ (fun z => g.val (P.map (e.val.symm z))) (e.val y) (v j))

theorem exists_boundaryLogPullbackSections {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    ∃! L : LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
      LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p,
      BoundaryLogPullbackLaw P O p L := by
  exact CodexAIGC.LogarithmicPullbackSections.exists_map
    E.divisor.analytic C.divisor.analytic P.map P.holomorphic P.boundary O p

def boundaryLogPullbackSections {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :=
  Classical.choose (exists_boundaryLogPullbackSections P O p)

theorem exists_boundaryLogPullbackMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) :
    ∃! r : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic),
      ∀ (p : ℕ) (O : Opens C.ambient.analytic.space) (a : LogarithmicForm C.divisor.analytic O p),
        ((((logarithmicTermIso C.divisor.analytic p).inv ≫ r.f p ≫
          (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
            (logarithmicTermIso E.divisor.analytic p).hom).hom.app (op O)).hom)
          (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) =
        (((logSectionUnit E.divisor.analytic p).app
          (op (Opens.comap P.map.hom O))).hom (boundaryLogPullbackSections P O p a)) := by
  exact CodexAIGC.LogarithmicPullbackComplex.exists_map
    E.divisor.analytic C.divisor.analytic P.map P.holomorphic P.boundary
    (boundaryLogPullbackSections P)
    (fun O p => (Classical.choose_spec (exists_boundaryLogPullbackSections P O p)).1)

def boundaryLogPullbackMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) :=
  Classical.choose (exists_boundaryLogPullbackMap P)

def boundaryLogPullbackToGodement {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) :
    logarithmicDeRham C.divisor.analytic ⟶
      (derivedBifilteredPush P.map (logBifiltered E.divisor.analytic)).complex :=
  boundaryLogPullbackMap P ≫ directImageComplexMap ℂ P.map
    ((nativeGodementTotalAugmentation ℂ E.ambient.analytic.space).app
      (logarithmicDeRham E.divisor.analytic))

theorem boundaryLogPullback_agrees_strict {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :
    boundaryLogPullbackMap P.toBoundaryCompatible = logPullbackMap P := by
  have sections_eq (O : Opens C.ambient.analytic.space) (p : ℕ) :
      boundaryLogPullbackSections P.toBoundaryCompatible O p = logPullbackSections P O p := by
    let Q := P.toBoundaryCompatible
    let b : LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
        LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p :=
      boundaryLogPullbackSections Q O p
    have hb : BoundaryLogPullbackLaw Q O p b :=
      (Classical.choose_spec (exists_boundaryLogPullbackSections Q O p)).1
    have h : LogPullbackLaw P O p b := by
      intro a e g y hy hyo he hg v
      exact hb a e g y hy hyo he hg v
    exact (Classical.choose_spec (exists_logPullbackSections P O p)).2 b h
  let Q := P.toBoundaryCompatible
  let r : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic) :=
    boundaryLogPullbackMap Q
  change r = logPullbackMap P
  apply (Classical.choose_spec (exists_logPullbackMap P)).2 r
  intro p O a
  rw [← sections_eq O p]
  exact (Classical.choose_spec (exists_boundaryLogPullbackMap Q)).1 p O a

/-- The MHC target retains the original filtrations through derived pushforward. -/
theorem boundary_lemma_4_12 {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) :
    ∃ H : NativeGeneralSheafMixedHodgeComplex IntegerCoefficients C.ambient.analytic.space,
    ∃ hs : H.source = godementDerivedPushPlus IntegerCoefficients P.map
      (hodgeDeRhamSheafMHC E).source,
    ∃ hr : H.rationalized = derivedFilteredPush RationalCoefficients P.map
      (hodgeDeRhamSheafMHC E).rationalized,
    ∃ hn : H.native = derivedBifilteredPush P.map (hodgeDeRhamSheafMHC E).native,
    ∃ u : (hodgeDeRhamSheafMHC C) ⟶ H,
      (hn ▸ u.native.weighted.chainMap) = boundaryLogPullbackToGodement P := by sorry

theorem godementDerivedPushTerm_acyclic (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) (n : ℤ) :
    NativeGlobalSectionsAcyclic R T ((godementDerivedPushPlus R f C).obj.X n) := by
  obtain ⟨d,hd⟩ := C.property
  letI := hd
  exact CodexAIGC.GodementTotalPushAcyclic.totalTerm_acyclic R f C.obj d n

/-- RΓ Rf_* = RΓ in the very Godement model used by the MHC morphism. -/
def godementDerivedPushHyperIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) (k : ℤ) :
    hypercohomology R T (godementDerivedPushPlus R f C) k ≅ hypercohomology R S C k :=
  nativeAcyclicHypercohomologyComputedIso R T (godementDerivedPushPlus R f C)
    (godementDerivedPushTerm_acyclic R f C) k ≪≫
  (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso
    (globalPushforwardComplexIso R f ((NativeGodement.totalResolutionFunctor R S).obj C.obj)) ≪≫
  (nativeGodementHypercohomologyComputedIso R S C k).symm

def boundaryLogHypercohomologyPullback {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) (k : ℤ) :
    hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k ⟶
      hypercohomology ℂ E.ambient.analytic.space (logarithmicPlus E.divisor.analytic) k :=
  (hypercohomologyComparisonFunctor C.ambient.analytic.space ℂ k).map
    (show logarithmicPlus C.divisor.analytic ⟶
      godementDerivedPushPlus ℂ P.map (logarithmicPlus E.divisor.analytic) from
        ⟨boundaryLogPullbackToGodement P⟩) ≫
  (godementDerivedPushHyperIso ℂ P.map (logarithmicPlus E.divisor.analytic) k).hom

structure CompactifiedVarietyMap {U V : SmoothVariety} (f : VarietyMorphism U V)
    (C : GoodCompactification U) (E : GoodCompactification V) where
  extension : VarietyMorphism C.ambient E.ambient
  algebraic_square : C.openEmbedding.algebraic ≫ extension.algebraic =
    f.algebraic ≫ E.openEmbedding.algebraic
  analytic_square : C.openEmbedding.analyticMap ≫ extension.analyticMap =
    f.analyticMap ≫ E.openEmbedding.analyticMap

theorem exists_compactifiedVarietyMap {U V : SmoothVariety} (f : VarietyMorphism U V) :
    ∃ C : GoodCompactification U, ∃ E : GoodCompactification V,
      Nonempty (CompactifiedVarietyMap f C E) := by
  obtain ⟨C, E, g, ha, ht⟩ := exists_compactifiedAlgebraicMap f
  exact ⟨C, E, ⟨g, ha, ht⟩⟩

theorem CompactifiedVarietyMap.boundary {U V : SmoothVariety} {f : VarietyMorphism U V}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactifiedVarietyMap f C E) :
    P.extension.analyticMap ⁻¹' E.divisor.analytic.support ⊆ C.divisor.analytic.support := by 
  intro x hx
  change P.extension.analyticMap x ∈ E.divisor.analytic.support at hx
  by_contra hC
  let u := C.complementEquiv.symm ⟨x,hC⟩
  have hu : C.openEmbedding.analyticMap u = x := by
    rw [C.inclusion_eq]
    exact congrArg Subtype.val (C.complementEquiv.apply_symm_apply ⟨x,hC⟩)
  have hs := ConcreteCategory.congr_hom P.analytic_square u
  change P.extension.analyticMap (C.openEmbedding.analyticMap u) =
    E.openEmbedding.analyticMap (f.analyticMap u) at hs
  rw [hu,E.inclusion_eq] at hs
  rw [hs] at hx
  exact (E.complementEquiv (f.analyticMap u)).property hx

def CompactifiedVarietyMap.toLogPairMap {U V : SmoothVariety} {f : VarietyMorphism U V}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactifiedVarietyMap f C E) :
    BoundaryCompatibleLogPairMap E C :=
  ⟨P.extension.analyticMap, varietyMorphism_holomorphic P.extension, P.boundary⟩

/-- IV.18's final clause, for each extension, with the induced cohomology map fixed. -/
theorem proposition_4_18_extension_naturality {U V : SmoothVariety} {f : VarietyMorphism U V}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactifiedVarietyMap f C E) (k : ℤ) :
    (varietyLogComparison C k).toLinearMap.comp
      ((varietyHodgePullback f k).linear.baseChange ℂ) =
    (boundaryLogHypercohomologyPullback P.toLogPairMap k).hom.comp
      (varietyLogComparison E k).toLinearMap := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exists_boundaryLogPullbackSections

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exists_boundaryLogPullbackMap

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.boundaryLogPullback_agrees_strict
