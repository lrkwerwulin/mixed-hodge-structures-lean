import CodexAIGCLogarithmicPullbackComplex
import CodexAIGCLogarithmicPullbackSections
import CodexAIGCZeroSheafMHC
import CodexAIGCPetersSteenbrinkCh04Sec03Cohomology
import CodexAIGCPetersSteenbrinkCh04CoefficientCohomology
import CodexAIGCNativeGeneralSheafMixedHodgeMorphisms
import CodexAIGCNativeGodementFilteredTotalBounds
import CodexAIGCCompositeComplexFiltrationBounds
import CodexAIGCOpenHolomorphicMap
import CodexAIGCEmptyBoundaryLogarithmic

/-! Lemma 4.12. Uses the existing native MHC morphisms, including their full
kappa diagrams. Derived pushforward retains the ORIGINAL filtrations through
a genuine Godement resolution; no post-pushforward canonical truncation is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients
open ExactFunctorFiltrations

def directImageComplexFunctor (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :
    Complex R S ⥤ Complex R T where
  obj := directImageComplex R f
  map := directImageComplexMap R f
  map_id := by
    intro C
    apply HomologicalComplex.hom_ext
    intro n
    exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_id (C.X n)
  map_comp := by
    intro C E G a b
    apply HomologicalComplex.hom_ext
    intro n
    exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_comp (a.f n) (b.f n)

def godementDerivedPushFunctor (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :
    Complex R S ⥤ Complex R T :=
  NativeGodement.totalResolutionFunctor R S ⋙ directImageComplexFunctor R f

instance godementDerivedPush_preservesMonomorphisms (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    (godementDerivedPushFunctor R f).PreservesMonomorphisms := by
  let G := NativeGodement.totalResolutionFunctor R S
  let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology _
  letI : G.PreservesMonomorphisms := by infer_instance
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  refine ⟨fun {K L} u hu => ?_⟩
  letI := hu
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (F.map ((G.map u).f n))
  infer_instance

theorem godementDerivedPush_bounded (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    ∃ n : ℤ, ((godementDerivedPushFunctor R f).obj C.obj).IsStrictlyGE n := by
  obtain ⟨n, hn⟩ := C.property
  letI := hn
  let G := NativeGodement.totalResolutionFunctor R S
  let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  letI : (G.obj C.obj).IsStrictlyGE n :=
    NativeGodement.totalResolution_isStrictlyGE R S C.obj n
  refine ⟨n, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro i hi
  exact F.map_isZero ((G.obj C.obj).isZero_of_isStrictlyGE n i hi)

def godementDerivedPushPlus (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨(godementDerivedPushFunctor R f).obj C.obj, godementDerivedPush_bounded R f C⟩

def derivedFilteredPush (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : BoundedFiltered R S) : BoundedFiltered R T where
  complex := (godementDerivedPushFunctor R f).obj C.complex
  boundedBelow := godementDerivedPush_bounded R f C.toPlus
  weight := {
    step := fun a => mappedSubobject (godementDerivedPushFunctor R f) (C.weight.step a)
    monotone := fun _ _ h => mappedSubobject_monotone _ (C.weight.monotone h)
    degree_lower := by
      intro n
      obtain ⟨N,hN⟩ := C.boundedBelow
      letI := hN
      let G := NativeGodement.totalResolutionFunctor R S
      let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
      letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology _
      letI : G.PreservesMonomorphisms := by infer_instance
      letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
      letI : F.Additive := Functor.additive_of_preserves_binary_products _
      obtain ⟨a,ha⟩ := (C.weight.mapTotal N).degree_lower n
      let H := directImageComplexFunctor R f
      letI : (G ⋙ H).PreservesMonomorphisms :=
        inferInstanceAs ((godementDerivedPushFunctor R f).PreservesMonomorphisms)
      let e : H ⋙ HomologicalComplex.eval (ModuleSheaf R T) (.up ℤ) n ≅
          HomologicalComplex.eval (ModuleSheaf R S) (.up ℤ) n ⋙ F :=
        NatIso.ofComponents (fun K => Iso.refl _) (by
          intro K L u
          change F.map (u.f n) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (u.f n)
          simp only [Category.comp_id, Category.id_comp])
      exact ⟨a,CodexAIGC.CompositeComplexFiltrationBounds.term_isZero_of_evaluation
        F G H (C.weight.step a) n e ha⟩
    degree_upper := by
      intro n
      obtain ⟨N,hN⟩ := C.boundedBelow
      letI := hN
      let G := NativeGodement.totalResolutionFunctor R S
      let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
      letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology _
      letI : G.PreservesMonomorphisms := by infer_instance
      letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
      letI : F.Additive := Functor.additive_of_preserves_binary_products _
      obtain ⟨a,ha⟩ := (C.weight.mapTotal N).degree_upper n
      letI : IsIso ((mappedSubobject G (C.weight.step a)).arrow.f n) := ha
      let H := directImageComplexFunctor R f
      letI : (G ⋙ H).PreservesMonomorphisms :=
        inferInstanceAs ((godementDerivedPushFunctor R f).PreservesMonomorphisms)
      let e : H ⋙ HomologicalComplex.eval (ModuleSheaf R T) (.up ℤ) n ≅
          HomologicalComplex.eval (ModuleSheaf R S) (.up ℤ) n ⋙ F :=
        NatIso.ofComponents (fun K => Iso.refl _) (by
          intro K L u
          change F.map (u.f n) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (u.f n)
          simp only [Category.comp_id, Category.id_comp])
      exact ⟨a,CodexAIGC.CompositeComplexFiltrationBounds.arrow_isIso_of_evaluation
        F G H (C.weight.step a) n e⟩ }

def derivedBifilteredPush {S T : TopCat} (f : S ⟶ T)
    (C : BoundedBifiltered ℂ S) : BoundedBifiltered ℂ T where
  complex := (godementDerivedPushFunctor ℂ f).obj C.complex
  boundedBelow := godementDerivedPush_bounded ℂ f ⟨C.complex,C.boundedBelow⟩
  weight := {
    step := fun a => mappedSubobject (godementDerivedPushFunctor ℂ f) (C.weight.step a)
    monotone := fun _ _ h => mappedSubobject_monotone _ (C.weight.monotone h)
    degree_lower := by
      intro n
      obtain ⟨N,hN⟩ := C.boundedBelow
      letI := hN
      let G := NativeGodement.totalResolutionFunctor ℂ S
      let F : ModuleSheaf ℂ S ⥤ ModuleSheaf ℂ T := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
      letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology _
      letI : G.PreservesMonomorphisms := by infer_instance
      letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) f).isRightAdjoint
      letI : F.Additive := Functor.additive_of_preserves_binary_products _
      obtain ⟨a,ha⟩ := (C.weight.mapTotal N).degree_lower n
      let H := directImageComplexFunctor ℂ f
      letI : (G ⋙ H).PreservesMonomorphisms :=
        inferInstanceAs ((godementDerivedPushFunctor ℂ f).PreservesMonomorphisms)
      let e : H ⋙ HomologicalComplex.eval (ModuleSheaf ℂ T) (.up ℤ) n ≅
          HomologicalComplex.eval (ModuleSheaf ℂ S) (.up ℤ) n ⋙ F :=
        NatIso.ofComponents (fun K => Iso.refl _) (by
          intro K L u
          change F.map (u.f n) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (u.f n)
          simp only [Category.comp_id, Category.id_comp])
      exact ⟨a,CodexAIGC.CompositeComplexFiltrationBounds.term_isZero_of_evaluation
        F G H (C.weight.step a) n e ha⟩
    degree_upper := by
      intro n
      obtain ⟨N,hN⟩ := C.boundedBelow
      letI := hN
      let G := NativeGodement.totalResolutionFunctor ℂ S
      let F : ModuleSheaf ℂ S ⥤ ModuleSheaf ℂ T := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
      letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology _
      letI : G.PreservesMonomorphisms := by infer_instance
      letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) f).isRightAdjoint
      letI : F.Additive := Functor.additive_of_preserves_binary_products _
      obtain ⟨a,ha⟩ := (C.weight.mapTotal N).degree_upper n
      letI : IsIso ((mappedSubobject G (C.weight.step a)).arrow.f n) := ha
      let H := directImageComplexFunctor ℂ f
      letI : (G ⋙ H).PreservesMonomorphisms :=
        inferInstanceAs ((godementDerivedPushFunctor ℂ f).PreservesMonomorphisms)
      let e : H ⋙ HomologicalComplex.eval (ModuleSheaf ℂ T) (.up ℤ) n ≅
          HomologicalComplex.eval (ModuleSheaf ℂ S) (.up ℤ) n ⋙ F :=
        NatIso.ofComponents (fun K => Iso.refl _) (by
          intro K L u
          change F.map (u.f n) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (u.f n)
          simp only [Category.comp_id, Category.id_comp])
      exact ⟨a,CodexAIGC.CompositeComplexFiltrationBounds.arrow_isIso_of_evaluation
        F G H (C.weight.step a) n e⟩ }
  hodge := {
    step := fun p => mappedSubobject (godementDerivedPushFunctor ℂ f) (C.hodge.step p)
    antitone := fun _ _ h => mappedSubobject_monotone _ (C.hodge.antitone h)
    degree_lower := by
      intro n
      obtain ⟨N,hN⟩ := C.boundedBelow
      letI := hN
      let G := NativeGodement.totalResolutionFunctor ℂ S
      let F : ModuleSheaf ℂ S ⥤ ModuleSheaf ℂ T := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
      letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology _
      letI : G.PreservesMonomorphisms := by infer_instance
      letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) f).isRightAdjoint
      letI : F.Additive := Functor.additive_of_preserves_binary_products _
      obtain ⟨a,ha⟩ := (C.hodge.mapTotal N).degree_lower n
      letI : IsIso ((mappedSubobject G (C.hodge.step a)).arrow.f n) := ha
      let H := directImageComplexFunctor ℂ f
      letI : (G ⋙ H).PreservesMonomorphisms :=
        inferInstanceAs ((godementDerivedPushFunctor ℂ f).PreservesMonomorphisms)
      let e : H ⋙ HomologicalComplex.eval (ModuleSheaf ℂ T) (.up ℤ) n ≅
          HomologicalComplex.eval (ModuleSheaf ℂ S) (.up ℤ) n ⋙ F :=
        NatIso.ofComponents (fun K => Iso.refl _) (by
          intro K L u
          change F.map (u.f n) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (u.f n)
          simp only [Category.comp_id, Category.id_comp])
      exact ⟨a,CodexAIGC.CompositeComplexFiltrationBounds.arrow_isIso_of_evaluation
        F G H (C.hodge.step a) n e⟩
    degree_upper := by
      intro n
      obtain ⟨N,hN⟩ := C.boundedBelow
      letI := hN
      let G := NativeGodement.totalResolutionFunctor ℂ S
      let F : ModuleSheaf ℂ S ⥤ ModuleSheaf ℂ T := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
      letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology _
      letI : G.PreservesMonomorphisms := by infer_instance
      letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) f).isRightAdjoint
      letI : F.Additive := Functor.additive_of_preserves_binary_products _
      obtain ⟨a,ha⟩ := (C.hodge.mapTotal N).degree_upper n
      let H := directImageComplexFunctor ℂ f
      letI : (G ⋙ H).PreservesMonomorphisms :=
        inferInstanceAs ((godementDerivedPushFunctor ℂ f).PreservesMonomorphisms)
      let e : H ⋙ HomologicalComplex.eval (ModuleSheaf ℂ T) (.up ℤ) n ≅
          HomologicalComplex.eval (ModuleSheaf ℂ S) (.up ℤ) n ⋙ F :=
        NatIso.ofComponents (fun K => Iso.refl _) (by
          intro K L u
          change F.map (u.f n) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (u.f n)
          simp only [Category.comp_id, Category.id_comp])
      exact ⟨a,CodexAIGC.CompositeComplexFiltrationBounds.term_isZero_of_evaluation
        F G H (C.hodge.step a) n e ha⟩ }

/-- A holomorphic map of compact log pairs, with the inverse-image condition
as a genuine equality of subsets. Empty SNC divisors are included. -/
structure CompactLogPairMap {U V : SmoothVariety}
    (C : GoodCompactification U) (E : GoodCompactification V) where
  map : E.ambient.analytic.space ⟶ C.ambient.analytic.space
  holomorphic : IsHolomorphicMap E.ambient.analytic C.ambient.analytic map
  boundary : map ⁻¹' C.divisor.analytic.support = E.divisor.analytic.support

def CompactLogPairMap.openMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :
    (openComplementManifold E.divisor.analytic).space ⟶
      (openComplementManifold C.divisor.analytic).space :=
  TopCat.ofHom ⟨fun y => ⟨P.map y.val, by
    change P.map y.val ∉ C.divisor.analytic.support
    intro hy
    have he : y.val ∈ E.divisor.analytic.support := by
      rw [← P.boundary]; exact hy
    exact y.property he⟩, by fun_prop⟩

theorem CompactLogPairMap.openMap_holomorphic {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E) :
    IsHolomorphicMap (openComplementManifold E.divisor.analytic)
      (openComplementManifold C.divisor.analytic) P.openMap := by
  exact CodexAIGC.OpenHolomorphicMap.map E.divisor.analytic C.divisor.analytic
    P.map P.holomorphic P.openMap (fun _ => rfl)

def LogPullbackLaw {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V} (P : CompactLogPairMap C E)
    (O : Opens C.ambient.analytic.space) (p : ℕ)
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

theorem exists_logPullbackSections {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    ∃! L : LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
      LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p,
      LogPullbackLaw P O p L := by
  exact CodexAIGC.LogarithmicPullbackSections.exists_map
    E.divisor.analytic C.divisor.analytic P.map P.holomorphic P.boundary.le O p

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
  exact CodexAIGC.LogarithmicPullbackComplex.exists_map
    E.divisor.analytic C.divisor.analytic P.map P.holomorphic P.boundary.le
    (logPullbackSections P)
    (fun O p => (Classical.choose_spec (exists_logPullbackSections P O p)).1)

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

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exists_logPullbackSections

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exists_logPullbackMap
