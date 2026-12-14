import CodexAIGCImmersionAtlasEquivalence
import CodexAIGCSNCBoundaryOnIntersection
import CodexAIGCSNCTransport
import CodexAIGCAnalyticImmersionFactor
import CodexAIGCChartHolomorphicComposition
import CodexAIGCSNCIntersectionPatch
import CodexAIGCSNCIntersectionCoproduct
import CodexAIGCPermutedAdaptedChart
import CodexAIGCRestrictedAnalyticChart
import CodexAIGCPetersSteenbrinkCh04Sec01Complete
import CodexAIGCRationalTateTensorFunctor
import CodexAIGCTatePeriodAction
import Mathlib.Tactic.FunProp

/-! IV.2 prerequisites: genuine intersections, disjoint unions, induced complex
manifold structures and the already existing literal Tate lattice. No residue
isomorphism, Gysin identity or purity conclusion is assumed in these structures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

def IsHolomorphicMap (X Y : AnalyticManifold) (f : X.space ⟶ Y.space) : Prop :=
  ∀ e : Chart X, ∀ g : Chart Y,
    AnalyticOnNhd ℂ (fun z => g.val (f (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' g.val.source)

def IsHolomorphicImmersion (X Y : AnalyticManifold) (f : X.space ⟶ Y.space) : Prop :=
  IsHolomorphicMap X Y f ∧ ∀ x : X.space, ∃ e : Chart X, ∃ g : Chart Y,
    x ∈ e.val.source ∧ f x ∈ g.val.source ∧
      Function.Injective (fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val x))

/-- An induced complex-manifold structure on a fixed topological immersion.
The map and underlying space are fixed, and its derivative must be injective. -/
structure AnalyticImmersionModel (T : TopCat) (X : AnalyticManifold)
    (f : T ⟶ X.space) (n : ℕ) where
  analytic : AnalyticManifold
  underlying : analytic.space ≃ₜ T
  dimension_eq : analytic.dimension = n
  holomorphicImmersion : IsHolomorphicImmersion analytic X
    (TopCat.ofHom ⟨fun x => f (underlying x), by fun_prop⟩)

def AnalyticImmersionModel.map {T : TopCat} {X : AnalyticManifold}
    {f : T ⟶ X.space} {n} (A : AnalyticImmersionModel T X f n) :
    A.analytic.space ⟶ X.space :=
  TopCat.ofHom ⟨fun x => f (A.underlying x), by fun_prop⟩

def intersectionSet {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : Set X.space :=
  {x | ∀ i ∈ I, x ∈ D.component i}

theorem intersectionSet_closed {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : IsClosed (intersectionSet D I) := by
  change IsClosed {x | ∀ i ∈ I, x ∈ D.component i}
  simp only [Set.setOf_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ => D.component_closed i))

def intersectionSpace {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : TopCat := TopCat.of (intersectionSet D I)

def intersectionInclusion {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : intersectionSpace D I ⟶ X.space :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev IntersectionIndex {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (m : ℕ) := {I : Finset (Fin D.count) // I.card = m}

instance intersectionIndexFintype {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) : Fintype (IntersectionIndex D m) :=
  inferInstanceAs (Fintype {I : Finset (Fin D.count) // I.card = m})

/-- D(m) is a disjoint union, not the set-theoretic union of the strata. -/
def multipleIntersectionSpace {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) : TopCat :=
  TopCat.of (Σ I : IntersectionIndex D m, intersectionSpace D I.val)

def multipleIntersectionMap {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    multipleIntersectionSpace D m ⟶ X.space :=
  TopCat.ofHom ⟨fun y => y.2.val, by
    apply continuous_sigma
    intro I
    exact continuous_subtype_val⟩

/-- Existence of the induced submanifold structure is a separate geometric theorem.
Empty intersections are allowed; their chosen dimension is max(n-|I|,0). -/
theorem exists_intersectionModel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    Nonempty (AnalyticImmersionModel (intersectionSpace D I) X
      (intersectionInclusion D I) (X.dimension-I.card)) := by
  refine ⟨{
    analytic := SNCIntersectionPatch.manifold D I
    underlying := Homeomorph.refl _
    dimension_eq := rfl
    holomorphicImmersion := ?_
  }⟩
  constructor
  · intro e g
    exact SNCIntersectionPatch.holomorphic D I e g
  · intro x
    refine ⟨SNCIntersectionPatch.selectedChart D I x,(SNCIntersectionPatch.patch D I x).ambient,
      SNCIntersectionPatch.covers D I x,
      SNCIntersectionPatch.source_image D I x x (SNCIntersectionPatch.covers D I x),?_⟩
    exact SNCIntersectionPatch.derivative D I x


def intersectionModel {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) :
    AnalyticImmersionModel (intersectionSpace D I) X (intersectionInclusion D I)
      (X.dimension-I.card) := Classical.choice (exists_intersectionModel D I)

theorem exists_multipleIntersectionModel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    Nonempty (AnalyticImmersionModel (multipleIntersectionSpace D m) X
      (multipleIntersectionMap D m) (X.dimension-m)) := by
  refine ⟨{
    analytic := SNCIntersectionCoproduct.manifold D m
    underlying := Homeomorph.refl _
    dimension_eq := rfl
    holomorphicImmersion := ?_
  }⟩
  constructor
  · intro e g
    exact SNCIntersectionCoproduct.holomorphic D m e g
  · intro x
    refine ⟨SNCIntersectionCoproduct.selectedChart D m x,(SNCIntersectionCoproduct.patch D m x).ambient,
      SNCIntersectionCoproduct.covers D m x,
      (SNCIntersectionCoproduct.patch D m x).source_image x (SNCIntersectionCoproduct.covers D m x),?_⟩
    exact SNCIntersectionCoproduct.derivative D m x


def multipleIntersectionModel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    AnalyticImmersionModel (multipleIntersectionSpace D m) X
      (multipleIntersectionMap D m) (X.dimension-m) :=
  Classical.choice (exists_multipleIntersectionModel D m)

def remainingDivisorSupport {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : Set X.space :=
  {x | ∃ j : Fin D.count, j ∉ I ∧ x ∈ D.component j}

/-- The clean part of D_I excludes the intersections with components not in I. -/
def cleanIntersectionSet {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) : Set (intersectionSpace D I) :=
  {x | x.val ∉ remainingDivisorSupport D I}

def activeComponents {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (x : X.space) : Finset (Fin D.count) :=
  Finset.univ.filter (fun i => x ∈ D.component i)

theorem multipleIntersection_fibre_card {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (x : X.space) :
    Nat.card {y : multipleIntersectionSpace D m // multipleIntersectionMap D m y = x} =
      (activeComponents D x).card.choose m := by
  let E : {y : multipleIntersectionSpace D m // multipleIntersectionMap D m y = x} ≃
      ↥((activeComponents D x).powersetCard m) :=
    { toFun := fun y => ⟨y.val.1.val, Finset.mem_powersetCard.2 ⟨by
        intro i hi
        have hxi : y.val.2.val ∈ D.component i := y.val.2.property i hi
        have hy : y.val.2.val = x := y.property
        change i ∈ Finset.univ.filter (fun i => x ∈ D.component i)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy ▸ hxi⟩,
        y.val.1.property⟩⟩
      invFun := fun I => ⟨⟨⟨I.val, (Finset.mem_powersetCard.1 I.property).2⟩,
        ⟨x, by
          intro i hi
          have h := (Finset.mem_powersetCard.1 I.property).1 hi
          exact (Finset.mem_filter.1 h).2⟩⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨I, hI⟩, ⟨z, hz⟩⟩, h⟩
        change z = x at h
        subst z
        rfl
      right_inv := by intro I; rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_powersetCard m (activeComponents D x)

def orderedLabel {N : ℕ} (I : Finset (Fin N)) (j : Fin I.card) : Fin N :=
  (I.sort (· ≤ ·)).get ⟨j.val, by simpa using j.isLt⟩

theorem orderedLabel_mem {N : ℕ} (I : Finset (Fin N)) (j : Fin I.card) :
    orderedLabel I j ∈ I := by
  exact (Finset.mem_sort (· ≤ ·)).1 (List.get_mem _ _)

theorem orderedLabel_strictMono {N : ℕ} (I : Finset (Fin N)) :
    StrictMono (orderedLabel I) := by
  intro i j hij
  exact I.sortedLT_sort.strictMono_get (show
    (⟨i.val, by simpa using i.isLt⟩ : Fin (I.sort (· ≤ ·)).length) <
      ⟨j.val, by simpa using j.isLt⟩ from hij)

/-- Coordinates with the globally ordered I-components in the FIRST |I| slots. -/
structure IntersectionAdaptedChart {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (x : intersectionSpace D I) where
  adapted : AdaptedChart D.component x.val
  enough : I.card ≤ adapted.branches
  first_labels : ∀ j : Fin I.card, adapted.label (Fin.castLE enough j) = orderedLabel I j

theorem exists_intersectionAdaptedChart {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (x : intersectionSpace D I) : Nonempty (IntersectionAdaptedChart D I x) := by
  let c := Classical.choice (D.adapted x.val)
  have he (j : Fin I.card) : ∃ a : Fin c.branches, c.label a = orderedLabel I j := by
    have hx := x.property (orderedLabel I j) (orderedLabel_mem I j)
    obtain ⟨a,ha,hz⟩ := (c.component_equation (orderedLabel I j) x.val c.contains).mp hx
    exact ⟨a,ha⟩
  choose a ha using he
  have hi : Function.Injective a := by
    intro j k hjk
    apply (orderedLabel_strictMono I).injective
    exact (ha j).symm.trans ((congrArg c.label hjk).trans (ha k))
  let f : Fin I.card ↪ Fin c.branches := ⟨a,hi⟩
  have hk : I.card ≤ c.branches := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a hi
  obtain ⟨s,hs⟩ := FiniteBranchPermutation.exists_ordered hk f
  refine ⟨{adapted := PermutedAdaptedChart.chart c s, enough := hk, first_labels := ?_}⟩
  intro j
  change c.label (s (Fin.castLE hk j)) = orderedLabel I j
  rw [hs j]
  exact ha j


theorem exists_cleanAdaptedChart {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))
    (x : intersectionSpace D I) (hx : x ∈ cleanIntersectionSet D I) :
    ∃ c : IntersectionAdaptedChart D I x, c.adapted.branches = I.card := by
  let c := Classical.choice (exists_intersectionAdaptedChart D I x)
  have hs (j : Fin D.count) (hj : j ∈ I) : ∃ k : Fin I.card, orderedLabel I k = j := by
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).2 hj)
    exact ⟨⟨k.val,by simpa using k.isLt⟩,hk⟩
  have hn (a : Fin c.adapted.branches) (ha : ¬a.val < I.card) :
      x.val ∉ D.component (c.adapted.label a) := by
    have hnot : c.adapted.label a ∉ I := by
      intro hi
      obtain ⟨k,hk⟩ := hs _ hi
      have he : Fin.castLE c.enough k = a :=
        c.adapted.label.injective ((c.first_labels k).trans hk)
      apply ha
      rw [← he]
      exact k.isLt
    intro hm
    exact hx ⟨c.adapted.label a,hnot,hm⟩
  have hz (a : Fin c.adapted.branches) (ha : ¬a.val < I.card) :
      c.adapted.chart.val x.val (Fin.castLE c.adapted.branches_le a) ≠ 0 := by
    intro hzero
    apply hn a ha
    exact (c.adapted.component_equation _ x.val c.adapted.contains).2 ⟨a,rfl,hzero⟩
  have hloc (a : Fin c.adapted.branches) : ∀ᶠ y in 𝓝 x.val,
      ¬a.val < I.card → c.adapted.chart.val y (Fin.castLE c.adapted.branches_le a) ≠ 0 := by
    by_cases ha : a.val < I.card
    · exact Filter.Eventually.of_forall (fun _ h => (h ha).elim)
    · have hc : ContinuousAt (fun y : X.space => c.adapted.chart.val y
          (Fin.castLE c.adapted.branches_le a)) x.val :=
        (continuous_apply _).continuousAt.comp (c.adapted.chart.val.continuousAt c.adapted.contains)
      exact (hc.eventually_ne (hz a ha)).mono (fun _ h _ => h)
  have hfull : ∀ᶠ y in 𝓝 x.val, y ∈ c.adapted.chart.val.source ∧
      ∀ a : Fin c.adapted.branches, ¬a.val < I.card →
        c.adapted.chart.val y (Fin.castLE c.adapted.branches_le a) ≠ 0 := by
    have hsource : ∀ᶠ y in 𝓝 x.val, y ∈ c.adapted.chart.val.source :=
      c.adapted.chart.val.open_source.mem_nhds c.adapted.contains
    exact hsource.and (Filter.eventually_all.mpr hloc)
  obtain ⟨O,hO,ho,hxo⟩ := eventually_nhds_iff.mp hfull
  let o : Opens X.space := ⟨O,ho⟩
  let a : AdaptedChart D.component x.val :=
    { chart := RestrictedAnalyticChart.chart c.adapted.chart o
      contains := by rw [RestrictedAnalyticChart.source]; exact ⟨c.adapted.contains,hxo⟩
      branches := I.card
      branches_le := c.enough.trans c.adapted.branches_le
      label := (Fin.castLEEmb c.enough).trans c.adapted.label
      component_equation := by
        intro j y hy
        rw [RestrictedAnalyticChart.source] at hy
        change y ∈ D.component j ↔ ∃ k : Fin I.card,
          c.adapted.label (Fin.castLE c.enough k) = j ∧
          c.adapted.chart.val y (Fin.castLE (c.enough.trans c.adapted.branches_le) k) = 0
        rw [c.adapted.component_equation j y hy.1]
        constructor
        · rintro ⟨b,hb,hbz⟩
          by_cases hb' : b.val < I.card
          · exact ⟨⟨b.val,hb'⟩,hb,hbz⟩
          · exact ((hO y hy.2).2 b hb' hbz).elim
        · rintro ⟨b,hb,hbz⟩
          exact ⟨Fin.castLE c.enough b,hb,hbz⟩ }
  refine ⟨{adapted := a,enough := le_rfl,first_labels := ?_},rfl⟩
  intro j
  exact c.first_labels j


/-- A labeled smooth divisor can have disconnected labeled components, so the
restrictions D_j intersect D_I do not require an artificial connectedness hypothesis. -/
structure IntersectionBoundary {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) where
  divisor : SimpleNormalCrossingDivisor (intersectionModel D I).analytic
  labels : Fin divisor.count ≃ {j : Fin D.count // j ∉ I}
  component_eq : ∀ j (x : (intersectionModel D I).analytic.space),
    x ∈ divisor.component j ↔
      ((intersectionModel D I).underlying x).val ∈ D.component (labels j).val

theorem exists_intersectionBoundary {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    Nonempty (IntersectionBoundary D I) := by
  let M := intersectionModel D I
  let h : M.analytic.space ≃ₜ (SNCIntersectionPatch.manifold D I).space := M.underlying
  let map := SNCIntersectionPatch.inclusion D I
  let f := M.map
  have hf : ∀ y, f y = map (h y) := fun _ => rfl
  have hol : AnalyticImmersionCoordinates.Holomorphic f := M.holomorphicImmersion.1
  have imm : ImmersionAtlasEquivalence.Immersive f := M.holomorphicImmersion.2
  have HF : HolomorphicHomeomorphChart.Forward h :=
    ImmersionAtlasEquivalence.forward map f h hf hol (SNCIntersectionPatch.patch D I)
      (SNCIntersectionPatch.covers D I)
  have HI : HolomorphicHomeomorphChart.Inverse h :=
    ImmersionAtlasEquivalence.inverse map f h hf hol (SNCIntersectionPatch.patch D I)
      (SNCIntersectionPatch.covers D I) M.dimension_eq imm
  let div := SNCTransport.divisor h M.dimension_eq.symm HF HI (SNCBoundaryOnIntersection.divisor D I)
  refine ⟨{
    divisor := div
    labels := SNCBoundaryLabels.labels D I
    component_eq := ?_
  }⟩
  intro j x
  exact Iff.rfl


def intersectionBoundary {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    IntersectionBoundary D I := Classical.choice (exists_intersectionBoundary D I)

def stratumSubsetMap {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {I J : Finset (Fin D.count)} (hJI : J ⊆ I) :
    (intersectionModel D I).analytic.space ⟶ (intersectionModel D J).analytic.space :=
  TopCat.ofHom ⟨fun x =>
    (intersectionModel D J).underlying.symm
      ⟨((intersectionModel D I).underlying x).val,
        by intro i hi; exact ((intersectionModel D I).underlying x).property i (hJI hi)⟩,
      by fun_prop⟩

theorem stratumSubsetMap_holomorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {I J : Finset (Fin D.count)} (hJI : J ⊆ I) :
    IsHolomorphicMap (intersectionModel D I).analytic (intersectionModel D J).analytic
      (stratumSubsetMap D hJI) := by
  let MI := intersectionModel D I
  let MJ := intersectionModel D J
  let A := SNCIntersectionPatch.manifold D J
  let map := SNCIntersectionPatch.inclusion D J
  let u : MI.analytic.space ⟶ A.space := TopCat.ofHom ⟨fun x =>
    ⟨(MI.underlying x).val,by intro j hj; exact (MI.underlying x).property j (hJI hj)⟩,by fun_prop⟩
  have hfI : ∀ y, MI.map y = map (u y) := fun _ => rfl
  have holI : AnalyticImmersionCoordinates.Holomorphic MI.map := MI.holomorphicImmersion.1
  have hu : AnalyticImmersionCoordinates.Holomorphic (B := MI.analytic) (X := A) u :=
    AnalyticImmersionFactor.all_charts map MI.map u hfI holI
      (SNCIntersectionPatch.patch D J) (SNCIntersectionPatch.covers D J)
  let h : MJ.analytic.space ≃ₜ A.space := MJ.underlying
  let v : A.space ⟶ MJ.analytic.space := TopCat.ofHom ⟨h.symm,h.symm.continuous⟩
  have hfJ : ∀ y, MJ.map y = map (h y) := fun _ => rfl
  have holJ : AnalyticImmersionCoordinates.Holomorphic MJ.map := MJ.holomorphicImmersion.1
  have immJ : ImmersionAtlasEquivalence.Immersive MJ.map := MJ.holomorphicImmersion.2
  have hv : AnalyticImmersionCoordinates.Holomorphic (B := A) (X := MJ.analytic) v :=
    ImmersionAtlasEquivalence.inverse map MJ.map h hfJ holJ
      (SNCIntersectionPatch.patch D J) (SNCIntersectionPatch.covers D J) MJ.dimension_eq immJ
  have hc := ChartHolomorphicComposition.comp MI.analytic A MJ.analytic u v hu hv
  have hmap : u ≫ v = stratumSubsetMap D hJI := rfl
  rw [hmap] at hc
  exact hc


instance intersectionModel_compact {X : AnalyticManifold} [CompactSpace X.space]
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    CompactSpace (intersectionModel D I).analytic.space := by
  letI : CompactSpace (intersectionSpace D I) :=
    (isCompact_iff_compactSpace).1 (intersectionSet_closed D I).isCompact
  exact (intersectionModel D I).underlying.symm.compactSpace

instance multipleIntersectionModel_compact {X : AnalyticManifold} [CompactSpace X.space]
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    CompactSpace (multipleIntersectionModel D m).analytic.space := by
  letI (I : IntersectionIndex D m) : CompactSpace (intersectionSpace D I.val) :=
    (isCompact_iff_compactSpace).1 (intersectionSet_closed D I.val).isCompact
  letI : CompactSpace (multipleIntersectionSpace D m) :=
    inferInstanceAs (CompactSpace (Σ I : IntersectionIndex D m, intersectionSpace D I.val))
  exact (multipleIntersectionModel D m).underlying.symm.compactSpace

/-- Scheme-theoretic iterated intersections: the universal property is a genuine
finite fibre product over the ambient scheme, with the induced analytic manifold. -/
structure AlgebraicIntersectionModel {X : SmoothVariety}
    (D : AlgebraicSNCDivisor X) (I : Finset (Fin D.analytic.count)) where
  variety : SmoothVariety
  analytic_eq : variety.analytic = (intersectionModel D.analytic I).analytic
  inclusion : VarietyMorphism variety X
  componentMap : ∀ i : {i : Fin D.analytic.count // i ∈ I},
    variety.scheme ⟶ D.componentScheme i.val
  component_comm : ∀ i, componentMap i ≫ D.immersion i.val = inclusion.algebraic
  analytic_comm : ∀ x, inclusion.analyticMap x =
    (intersectionModel D.analytic I).map (by simpa [analytic_eq] using x)
  universal : ∀ (T : AlgebraicGeometry.Scheme) (g : T ⟶ X.scheme)
    (lifts : ∀ i : {i : Fin D.analytic.count // i ∈ I}, T ⟶ D.componentScheme i.val),
      (∀ i, lifts i ≫ D.immersion i.val = g) →
        ∃! h : T ⟶ variety.scheme,
          h ≫ inclusion.algebraic = g ∧ ∀ i, h ≫ componentMap i = lifts i

theorem exists_algebraicIntersectionModel {X : SmoothVariety}
    (D : AlgebraicSNCDivisor X) (I : Finset (Fin D.analytic.count)) :
    Nonempty (AlgebraicIntersectionModel D I) := by sorry

/-- Literal rational Tate lines and tensors are reused from the existing MHS project. -/
abbrev TwistedCohomology (R : Type) [Field R] [Algebra ℚ R] (T : TopCat)
    (k w : ℤ) : ModuleCat R :=
  (RationalTateTensor.moduleFunctor R w).obj (ordinaryCohomology R T k)

/-- Complex realization includes the actual (2*pi*i)^w factor.
The lattice-basis isomorphism alone would silently lose the residue normalization. -/
def twistComplexRealization (T : TopCat) (k w : ℤ) :
    TwistedCohomology ℂ T k w ≃ₗ[ℂ] ordinaryCohomology ℂ T k :=
  (RationalTateTensor.basisEquiv ℂ w (ordinaryCohomology ℂ T k)).trans
    (TatePeriodAction.equiv (ordinaryCohomology ℂ T k) w)

local instance rationalComplexModule (M : ModuleCat ℂ) : Module ℚ M :=
  Module.compHom M (algebraMap ℚ ℂ)

theorem twistComplexRealization_tmul (T : TopCat) (k w : ℤ)
    (v : ordinaryCohomology ℂ T k) (t : TateComplexLattice.Carrier ℚ w) :
    twistComplexRealization T k w (v ⊗ₜ[ℚ] t) = (t : ℂ) • v := by
  change TateComplexLattice.period w •
    ((algebraMap ℚ ℂ ((RationalTateTensor.lineBasis w).symm t)) • v) = (t : ℂ) • v
  rw [smul_smul, mul_comm]
  exact congrArg (fun c : ℂ => c • v)
    (TateComplexLattice.coefficientEquiv_symm_period ℚ w
      RationalTateTensor.rationalComplexEmbedding_injective t)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
