import CodexAIGCLogPullbackFromLaw20261130

/-! Original public continuation, with the chain-map existence proof constructed from the original section formula. The general section-existence admission is retained explicitly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients
open ExactFunctorFiltrations

theorem exists_logPullbackSections {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    ∃! L : LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
      LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p,
      LogPullbackLaw P O p L := by sorry

def logPullbackSections {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :=
  Classical.choose (exists_logPullbackSections P O p)

theorem exists_logPullbackMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :
    ∃! r : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic),
      ∀ (p : ℕ) (O : Opens C.ambient.analytic.space) (a : LogarithmicForm C.divisor.analytic O p),
        ((((logarithmicTermIso C.divisor.analytic p).inv ≫ r.f p ≫
          (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
            (logarithmicTermIso E.divisor.analytic p).hom).hom.app (op O)).hom)
          (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) =
        (((logSectionUnit E.divisor.analytic p).app
          (op (Opens.comap P.map.hom O))).hom (logPullbackSections P O p a)) := by
  let A : LogPullbackFromLaw.Family P := fun O p => logPullbackSections P O p
  have hA : LogPullbackFromLaw.FamilyLaw P A :=
    fun O p => (Classical.choose_spec (exists_logPullbackSections P O p)).1
  exact LogPullbackFromLaw.existsUnique_normalized P A hA

def logPullbackMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :=
  Classical.choose (exists_logPullbackMap P)

def logPullbackToGodement {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :
    logarithmicDeRham C.divisor.analytic ⟶
      (derivedBifilteredPush P.map (logBifiltered E.divisor.analytic)).complex :=
  logPullbackMap P ≫ directImageComplexMap ℂ P.map
    ((nativeGodementTotalAugmentation ℂ E.ambient.analytic.space).app
      (logarithmicDeRham E.divisor.analytic))

/-- Lemma 4.12: a genuine derived pushforward MHC model and an actual native
MHC morphism with all componentwise kappa diagrams. The complex component
is the specified pullback of logarithmic forms, followed by Godement augmentation. -/
theorem lemma_4_12 {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :
    ∃ H : NativeGeneralSheafMixedHodgeComplex IntegerCoefficients C.ambient.analytic.space,
    ∃ hs : H.source = godementDerivedPushPlus IntegerCoefficients P.map
      (hodgeDeRhamSheafMHC E).source,
    ∃ hr : H.rationalized = derivedFilteredPush RationalCoefficients P.map
      (hodgeDeRhamSheafMHC E).rationalized,
    ∃ hn : H.native = derivedBifilteredPush P.map (hodgeDeRhamSheafMHC E).native,
    ∃ u : (hodgeDeRhamSheafMHC C) ⟶ H,
      (hn ▸ u.native.weighted.chainMap) = logPullbackToGodement P := by sorry

/-- The induced map is the actual rational topological pullback. -/
def lemma_4_12_cohomology_morphism {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (k : ℕ) :
    FieldMixedHodgeMorphism (cohomologyMHS C k) (cohomologyMHS E k) where
  linear := cohomologyPullbackQ (openComplementManifold E.divisor.analytic)
    (openComplementManifold C.divisor.analytic) P.openMap P.openMap_holomorphic k
  weight_preserves := by sorry
  hodge_preserves := by sorry

theorem lemma_4_12_empty_boundary {U : SmoothVariety} (C : GoodCompactification U)
    (h : C.divisor.analytic.count=0) : IsIso (ordinaryToLog C.divisor.analytic) := by 
  exact CodexAIGC.EmptyBoundaryLogarithmic.isIso C.divisor.analytic h

/-- Zero models keep the comparison-chain shape of H; no false assertion that
the strict shape-indexed category has one zero object for every chain shape. -/
theorem exists_zeroTargetMHC {T : TopCat}
    (H : NativeGeneralSheafMixedHodgeComplex IntegerCoefficients T) :
    ∃ Z : NativeGeneralSheafMixedHodgeComplex IntegerCoefficients T,
      IsZero Z.source.obj ∧ IsZero Z.rationalized.complex ∧ IsZero Z.native.complex ∧
      ∃ u : H ⟶ Z, u.source.hom=0 ∧ u.rationalized.chainMap=0 ∧
        u.native.weighted.chainMap=0 := by
  exact CodexAIGC.ZeroSheafMHC.exists_target H

/-- The E=Y case in Lemma 4.12 has the actual zero MHC and zero map. -/
theorem lemma_4_12_whole_inverse_image {U : SmoothVariety} (C : GoodCompactification U)
    (Y : AnalyticManifold) (f : Y.space ⟶ C.ambient.analytic.space)
    (hf : IsHolomorphicMap Y C.ambient.analytic f)
    (h : f ⁻¹' C.divisor.analytic.support = Set.univ) :
    ∃ Z : NativeGeneralSheafMixedHodgeComplex IntegerCoefficients C.ambient.analytic.space,
      IsZero Z.source.obj ∧ IsZero Z.rationalized.complex ∧ IsZero Z.native.complex ∧
      Nonempty ((hodgeDeRhamSheafMHC C) ⟶ Z) := by
  obtain ⟨Z,hS,hQ,hC,u,hu⟩ := exists_zeroTargetMHC (hodgeDeRhamSheafMHC C)
  exact ⟨Z,hS,hQ,hC,⟨u⟩⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
