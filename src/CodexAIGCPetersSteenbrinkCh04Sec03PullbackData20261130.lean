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

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
end
