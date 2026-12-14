import CodexAIGCLogarithmicPullbackComplex
import CodexAIGCLogarithmicPullbackSections
import CodexAIGCPetersSteenbrinkCh04CompactKahler

/-!
Analytic compact Kahler log-pair pullback, using the Chapter IV native
comparison complexes. This extends the algebraic presentation of Lemma 4.12;
it does not assert that an arbitrary smooth proper algebraic variety is Kahler.
Construction and Hodge-preservation proofs still marked `sorry` are pending.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

/-- Positivity detects every nonzero real tangent vector. -/
theorem KahlerForm.nondegenerate {X : AnalyticManifold} (w : KahlerForm X)
    (e : Chart X) (z : Coordinates X) (hz : z ∈ e.val.target)
    (v : Coordinates X) (hv : ∀ u, w.form e z ![v, u] = 0) : v = 0 := by
  by_contra h
  have hp := w.positive e z hz v h
  rw [hv (Complex.I • v)] at hp
  exact (lt_irrefl (0 : ℝ)) hp

/-- No choice of Kahler form changes the underlying native MHC factory. -/
theorem kahlerMHC_independent_of_form (X : AnalyticManifold)
    (hc : CompactSpace X.space) (D : SimpleNormalCrossingDivisor X)
    (w v : KahlerForm X) :
    kahlerHodgeDeRhamSheafMHC ⟨X, hc, w, D⟩ =
      kahlerHodgeDeRhamSheafMHC ⟨X, hc, v, D⟩ := by
  rfl

/-- The chosen rational filtration retains its defining image formula. -/
theorem kahlerRationalWeight_step (C : CompactKahlerLogPair) (k m : ℤ) :
    (kahlerRationalWeight C k).step m = kahlerRationalWeightStep C k m :=
  Classical.choose_spec (exists_kahlerRationalWeight C k) m

/-- On the actual complement, W is transported through the Godement augmentation. -/
theorem kahler_weight_formula (C : CompactKahlerLogPair) (k m : ℤ) :
    (kahlerCohomologyMHS C k).weight.step m =
      (kahlerRationalWeightStep C k m).map
        (godementOpenCohomologyIso ℚ C.divisor k).hom.hom := by
  change ((kahlerRationalWeight C k).step m).map _ = _
  rw [kahlerRationalWeight_step C k m]
  rfl

/-- The rational hypercohomology MHS agrees with the algebraic factory. -/
theorem kahlerCanonicalHyperMHS_agrees_algebraic {U : SmoothVariety}
    (C : GoodCompactification U) (w : KahlerForm C.ambient.analytic) (k : ℤ) :
    kahlerCanonicalHyperMHS ⟨C.ambient.analytic, C.compact, w, C.divisor.analytic⟩ k =
      canonicalHyperMHS C k := by
  rfl

/-- The comparison also agrees after transport to actual complement cohomology. -/
theorem kahlerCohomologyMHS_agrees_algebraic {U : SmoothVariety}
    (C : GoodCompactification U) (w : KahlerForm C.ambient.analytic) (k : ℤ) :
    kahlerCohomologyMHS ⟨C.ambient.analytic, C.compact, w, C.divisor.analytic⟩ k =
      cohomologyMHS C k := by
  rfl

/-- The resulting two filtrations do not depend on the supplied Kahler form. -/
theorem kahlerCohomologyMHS_independent_of_form (X : AnalyticManifold)
    (hc : CompactSpace X.space) (D : SimpleNormalCrossingDivisor X)
    (w v : KahlerForm X) (k : ℤ) :
    kahlerCohomologyMHS ⟨X, hc, w, D⟩ k =
      kahlerCohomologyMHS ⟨X, hc, v, D⟩ k := by
  rfl

/-- Geometry only; the map goes from E to C, so pullback goes from C to E. -/
structure KahlerLogPairMap (C E : CompactKahlerLogPair) where
  map : E.ambient.space ⟶ C.ambient.space
  holomorphic : IsHolomorphicMap E.ambient C.ambient map
  boundary : map ⁻¹' C.divisor.support = E.divisor.support

/-- Restriction of the actual continuous map to the open complements. -/
def KahlerLogPairMap.openMap {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) :
    (openComplementManifold E.divisor).space ⟶
      (openComplementManifold C.divisor).space :=
  TopCat.ofHom ⟨fun y => ⟨P.map y.val, by
    change P.map y.val ∉ C.divisor.support
    intro hy
    have he : y.val ∈ E.divisor.support := by
      rw [← P.boundary]
      exact hy
    exact y.property he⟩, by fun_prop⟩

@[simp] theorem KahlerLogPairMap.openMap_val {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) (y : (openComplementManifold E.divisor).space) :
    (P.openMap y).val = P.map y.val := rfl

/-- The normalization is the coordinate differential of the given map. -/
def KahlerLogPullbackLaw {C E : CompactKahlerLogPair} (P : KahlerLogPairMap C E)
    (O : Opens C.ambient.space) (p : ℕ)
    (L : LogarithmicForm C.divisor O p →ₗ[ℂ]
      LogarithmicForm E.divisor (Opens.comap P.map.hom O) p) : Prop :=
  ∀ a (e : Chart E.ambient) (g : Chart C.ambient) (y : E.ambient.space),
    y ∈ Opens.comap P.map.hom O → y ∈ E.divisor.openComplement →
    y ∈ e.val.source → P.map y ∈ g.val.source →
    ∀ v : Fin p → Coordinates E.ambient,
      (L a).val.val e (e.val y) v =
        a.val.val g (g.val (P.map y))
          (fun j => fderiv ℂ (fun z => g.val (P.map (e.val.symm z))) (e.val y) (v j))

theorem exists_kahlerLogPullbackSections {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) (O : Opens C.ambient.space) (p : ℕ) :
    ∃! L : LogarithmicForm C.divisor O p →ₗ[ℂ]
      LogarithmicForm E.divisor (Opens.comap P.map.hom O) p,
      KahlerLogPullbackLaw P O p L := by
  exact CodexAIGC.LogarithmicPullbackSections.exists_map
    E.divisor C.divisor P.map P.holomorphic P.boundary.le O p

def kahlerLogPullbackSections {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) (O : Opens C.ambient.space) (p : ℕ) :=
  Classical.choose (exists_kahlerLogPullbackSections P O p)

theorem kahlerLogPullbackSections_spec {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) (O : Opens C.ambient.space) (p : ℕ) :
    KahlerLogPullbackLaw P O p (kahlerLogPullbackSections P O p) :=
  (Classical.choose_spec (exists_kahlerLogPullbackSections P O p)).1

theorem exists_kahlerLogPullbackMap {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) :
    ∃! r : logarithmicDeRham C.divisor ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor),
      ∀ (p : ℕ) (O : Opens C.ambient.space) (a : LogarithmicForm C.divisor O p),
        ((((logarithmicTermIso C.divisor p).inv ≫ r.f p ≫
          (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
            (logarithmicTermIso E.divisor p).hom).hom.app (op O)).hom)
          (((logSectionUnit C.divisor p).app (op O)).hom a) =
        (((logSectionUnit E.divisor p).app
          (op (Opens.comap P.map.hom O))).hom (kahlerLogPullbackSections P O p a)) := by
  exact CodexAIGC.LogarithmicPullbackComplex.exists_map
    E.divisor C.divisor P.map P.holomorphic P.boundary.le
    (kahlerLogPullbackSections P)
    (fun O p => (Classical.choose_spec (exists_kahlerLogPullbackSections P O p)).1)

def kahlerLogPullbackMap {C E : CompactKahlerLogPair} (P : KahlerLogPairMap C E) :=
  Classical.choose (exists_kahlerLogPullbackMap P)

def kahlerLogPullbackToGodement {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) :
    logarithmicDeRham C.divisor ⟶
      (derivedBifilteredPush P.map (logBifiltered E.divisor)).complex :=
  kahlerLogPullbackMap P ≫ directImageComplexMap ℂ P.map
    ((nativeGodementTotalAugmentation ℂ E.ambient.space).app
      (logarithmicDeRham E.divisor))

/-- Analytic analogue of Lemma 4.12: all comparison coherence is retained.
The derived filtrations are the original W and F carried through Godement. -/
theorem kahler_lemma_4_12 {C E : CompactKahlerLogPair} (P : KahlerLogPairMap C E) :
    ∃ H : NativeGeneralSheafMixedHodgeComplex IntegerCoefficients C.ambient.space,
    ∃ hs : H.source = godementDerivedPushPlus IntegerCoefficients P.map
      (kahlerHodgeDeRhamSheafMHC E).source,
    ∃ hr : H.rationalized = derivedFilteredPush RationalCoefficients P.map
      (kahlerHodgeDeRhamSheafMHC E).rationalized,
    ∃ hn : H.native = derivedBifilteredPush P.map (kahlerHodgeDeRhamSheafMHC E).native,
    ∃ u : (kahlerHodgeDeRhamSheafMHC C) ⟶ H,
      (hn ▸ u.native.weighted.chainMap) = kahlerLogPullbackToGodement P := by sorry

/-- The underlying rational map is continuous cohomological pullback. -/
def kahlerCohomologyPullback {C E : CompactKahlerLogPair}
    (P : KahlerLogPairMap C E) (k : ℤ) :
    FieldMixedHodgeMorphism (kahlerCohomologyMHS C k) (kahlerCohomologyMHS E k) where
  linear := (ordinaryContinuousPullback ℚ P.openMap k).hom
  weight_preserves := by sorry
  hodge_preserves := by sorry

/-- Whole inverse image is modeled by zero complexes, including the comparison chains. -/
theorem kahler_lemma_4_12_whole_inverse_image (C : CompactKahlerLogPair)
    (Y : AnalyticManifold) (f : Y.space ⟶ C.ambient.space)
    (_hf : IsHolomorphicMap Y C.ambient f) (_h : f ⁻¹' C.divisor.support = Set.univ) :
    ∃ Z : NativeGeneralSheafMixedHodgeComplex IntegerCoefficients C.ambient.space,
      IsZero Z.source.obj ∧ IsZero Z.rationalized.complex ∧ IsZero Z.native.complex ∧
      ∃ u : (kahlerHodgeDeRhamSheafMHC C) ⟶ Z,
        u.source.hom = 0 ∧ u.rationalized.chainMap = 0 ∧
          u.native.weighted.chainMap = 0 :=
  exists_zeroTargetMHC (kahlerHodgeDeRhamSheafMHC C)

/-- The original algebraic log-pair map gives this analytic geometry without
any new algebraicity or Hodge-preservation assumption. -/
def CompactLogPairMap.toKahler {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (wC : KahlerForm C.ambient.analytic)
    (wE : KahlerForm E.ambient.analytic) :
    KahlerLogPairMap ⟨C.ambient.analytic, C.compact, wC, C.divisor.analytic⟩
      ⟨E.ambient.analytic, E.compact, wE, E.divisor.analytic⟩ where
  map := P.map
  holomorphic := P.holomorphic
  boundary := P.boundary

@[simp] theorem CompactLogPairMap.toKahler_openMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (wC : KahlerForm C.ambient.analytic)
    (wE : KahlerForm E.ambient.analytic) :
    (P.toKahler wC wE).openMap = P.openMap := rfl

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exists_kahlerLogPullbackSections

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exists_kahlerLogPullbackMap
