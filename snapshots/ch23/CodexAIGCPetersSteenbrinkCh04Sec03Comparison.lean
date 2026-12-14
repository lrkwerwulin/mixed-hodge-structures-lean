import CodexAIGCPetersSteenbrinkCh04OpenLogComparison
import CodexAIGCGodementComparisonLift
import CodexAIGCCanonicalCoefficientFiltration
import CodexAIGCKInjectiveLift
import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

/-! Canonical Hodge-de Rham comparison diagram of IV.3. The comparison is
constructed from actual constant sections, Godement maps, adjunction units,
injective replacements and the genuine log inclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison
open ExactFunctorFiltrations

theorem exists_restrictWeightedMap {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) {C E : BoundedFiltered S T} (g : WeightedMap C E) :
    ∃! u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f),
      u.chainMap = (restrictComplex T f).map g.chainMap := by
  letI : (restrictComplex T f).PreservesMonomorphisms := by
    dsimp [restrictComplex]
    infer_instance
  let u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f) :=
    { chainMap := (restrictComplex T f).map g.chainMap
      weightMap m := (mappedSubobjectIso (restrictComplex T f) (C.weight.step m)).hom ≫
        (restrictComplex T f).map (g.weightMap m) ≫
        (mappedSubobjectIso (restrictComplex T f) (E.weight.step m)).inv
      comm m := by
        dsimp only [BoundedFiltered.restrictCoefficients, Increasing.restrictCoefficients]
        simp only [Category.assoc, mappedSubobjectIso_inv_arrow]
        rw [← Functor.map_comp, g.comm, Functor.map_comp,
          ← Category.assoc, mappedSubobjectIso_hom_arrow] }
  refine ⟨u, rfl, ?_⟩
  intro v hv
  apply WeightedMap.ext
  exact hv

def restrictWeightedFunctor {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) : BoundedFiltered S T ⥤ BoundedFiltered R T where
  obj C := C.restrictCoefficients f
  map g := Classical.choose (exists_restrictWeightedMap f g)
  map_id := by
    intro C
    apply WeightedMap.ext
    change (Classical.choose (exists_restrictWeightedMap f (𝟙 C))).chainMap = 𝟙 _
    rw [(Classical.choose_spec (exists_restrictWeightedMap f (𝟙 C))).1]
    exact (restrictComplex T f).map_id _
  map_comp := by
    intro C E G g h
    apply WeightedMap.ext
    change (Classical.choose (exists_restrictWeightedMap f (g ≫ h))).chainMap =
      (Classical.choose (exists_restrictWeightedMap f g)).chainMap ≫
        (Classical.choose (exists_restrictWeightedMap f h)).chainMap
    rw [(Classical.choose_spec (exists_restrictWeightedMap f (g ≫ h))).1,
      (Classical.choose_spec (exists_restrictWeightedMap f g)).1,
      (Classical.choose_spec (exists_restrictWeightedMap f h)).1]
    exact (restrictComplex T f).map_comp _ _

theorem restrictWeightedFunctor_quasiIso {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) {C E : BoundedFiltered S T} (g : C ⟶ E)
    (hg : FilteredQuasiIso S T g) :
    FilteredQuasiIso R T ((restrictWeightedFunctor f).map g) := by
  let F := restrictComplex T f
  letI : F.Additive := by dsimp [F, restrictComplex]; infer_instance
  letI : F.PreservesMonomorphisms := by dsimp [F, restrictComplex]; infer_instance
  letI : F.PreservesHomology := by dsimp [F, restrictComplex]; infer_instance
  let u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f) :=
    (restrictWeightedFunctor f).map g
  have hu : u.chainMap = F.map g.chainMap :=
    (Classical.choose_spec (exists_restrictWeightedMap f g)).1
  have hw (a : ℤ) : u.weightMap a ≫ (mappedSubobjectIso F (E.weight.step a)).hom =
      (mappedSubobjectIso F (C.weight.step a)).hom ≫ F.map (g.weightMap a) := by
    apply (cancel_mono (F.map (E.weight.step a).arrow)).1
    simp only [Category.assoc, mappedSubobjectIso_hom_arrow]
    rw [← Functor.map_comp, g.comm, Functor.map_comp,
      ← Category.assoc, mappedSubobjectIso_hom_arrow]
    exact (u.comm a).trans (congrArg
      (fun v => ((C.restrictCoefficients f).weight.step a).arrow ≫ v) hu)
  intro m
  let eC := C.restrictCoefficientsGradedIso f m
  let eE := E.restrictCoefficientsGradedIso f m
  have hC : cokernel.π ((C.restrictCoefficients f).weight.gradedInclusion m) ≫ eC.hom =
      (mappedSubobjectIso F (C.weight.step m)).hom ≫ F.map (cokernel.π (C.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (C.weight.step (m-1)) (C.weight.step m) _
  have hE : cokernel.π ((E.restrictCoefficients f).weight.gradedInclusion m) ≫ eE.hom =
      (mappedSubobjectIso F (E.weight.step m)).hom ≫ F.map (cokernel.π (E.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (E.weight.step (m-1)) (E.weight.step m) _
  have hs : eC.hom ≫ F.map (g.gradedMap m) = u.gradedMap m ≫ eE.hom := by
    apply (cancel_epi (cokernel.π ((C.restrictCoefficients f).weight.gradedInclusion m))).1
    rw [← Category.assoc, hC, Category.assoc, ← Functor.map_comp]
    simp only [WeightedMap.gradedMap, cokernel.map, cokernel.π_desc]
    rw [Functor.map_comp, ← Category.assoc, ← hw m]
    rw [Category.assoc, ← hE]
    simp only [cokernel.π_desc_assoc, Category.assoc]
  letI : QuasiIso (g.gradedMap m) := hg m
  haveI : QuasiIso (F.map (g.gradedMap m)) := by dsimp [F, restrictComplex]; infer_instance
  exact quasiIso_of_arrow_mk_iso (F.map (g.gradedMap m))
    (u.gradedMap m) (Arrow.isoMk' _ _ eC eE hs).symm

theorem exists_canonicalCoefficientWeighted {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :
    ∃! u : WeightedMap (canonicalFiltered (godementDirectImagePlus R D))
      ((canonicalFiltered (godementDirectImagePlus S D)).restrictCoefficients f),
      u.chainMap = godementCoefficient D f := by
  exact CanonicalCoefficientFiltration.exists_map (godementDirectImagePlus R D)
    (godementDirectImagePlus S D) f (godementCoefficient D f)


def canonicalCoefficientWeighted {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :=
  Classical.choose (exists_canonicalCoefficientWeighted D f)

/-- The complete actual zigzag displayed in Proposition 4.11.
Only the first coefficient arrow is arbitrary for the pseudo-morphism relation;
it is nevertheless fixed by the genuine constant coefficient map. -/
def hodgeDeRhamBeta {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (f : R →+* ℂ) :
    SourceLinearWeightedSheafComparison f
      (canonicalFiltered (godementDirectImagePlus R D)) (logBifiltered D).weightFrontend where
  intermediate := (canonicalFiltered (godementDirectImagePlus ℂ D)).restrictCoefficients f
  first := canonicalCoefficientWeighted D f
  shape := .forward (.backward (.backward (.forward .nil)))
  tail := .forward
    ((restrictWeightedFunctor f).map (canonicalFilteredMap (godementToDerivedOpen D)))
    (restrictWeightedFunctor_quasiIso f _
      (canonicalFilteredMap_quasiIso _ (godementToDerivedOpen_quasiIso D)))
    (.backward
      ((restrictWeightedFunctor f).map (canonicalFilteredMap (puncturedToDerivedOpen D)))
      (restrictWeightedFunctor_quasiIso f _
        (canonicalFilteredMap_quasiIso _ (puncturedToDerivedOpen_quasiIso D)))
      (.backward
        ((restrictWeightedFunctor f).map (canonicalFilteredMap (logToPunctured D)))
        (restrictWeightedFunctor_quasiIso f _
          (canonicalFilteredMap_quasiIso _ (proposition_4_3_inclusion D)))
        (.forward ((restrictWeightedFunctor f).map (tauToWeight D))
          (restrictWeightedFunctor_quasiIso f _ (lemma_4_9_1 D)) (.nil _))))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
