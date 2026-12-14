import CodexAIGCAnalyticCoordinateQuotientGluing
import CodexAIGCCoordinateDeterminantWedge
import CodexAIGCStacksLogCoefficientDivision
import CodexAIGCLogCoordinateBasis
import CodexAIGCHolomorphicFiniteCoefficients
import Mathlib.CategoryTheory.Subobject.Lattice
import CodexAIGCScalarWedgeDifferential
import CodexAIGCCochainImageSubcomplex
import CodexAIGCHolomorphicChartOperations
import CodexAIGCDlogProductRule
import CodexAIGCChartBranchUnit
import CodexAIGCChartEquationRatio
import CodexAIGCHolomorphicLocalScalarProduct
import CodexAIGCRestrictedAnalyticChart
import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCNativeSheafHypercohomologyFiltration
import CodexAIGCNativeSheafComparisonHypercohomologyMate
import CodexAIGCNativeSheafCoefficientComplexFunctors
import CodexAIGCFieldCoefficientHodgeComplex
import CodexAIGCSubcomplexOfDegreeSubobjects

/-! Peters--Steenbrink IV.1, pp.89--92. Statement formalization.
W counts logarithmic factors in the complex; on H^k the weight step is W_(m-k).
F is the stupid decreasing filtration, without this weight shift.
All admitted mathematical results/construction lemmas are explicit and audited. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

/-- Normal crossings: locally the support is a union of coordinate hyperplanes.
This definition allows a component to meet itself. -/
structure NormalCrossingDivisor (X : AnalyticManifold) where
  support : Set X.space
  closed : IsClosed support
  local_equation : ∀ x : X.space, ∃ e : Chart X, x ∈ e.val.source ∧
    ∃ r : ℕ, ∃ hr : r ≤ X.dimension,
      ∀ y ∈ e.val.source, y ∈ support ↔
        ∃ i : Fin r, e.val y (Fin.castLE hr i) = 0

/-- A labeled adapted chart. Injectivity of branch labels is the additional
simple/strict normal crossing condition, excluding self-intersections. -/
structure AdaptedChart {X : AnalyticManifold} {N : ℕ}
    (D : Fin N → Set X.space) (x : X.space) where
  chart : Chart X
  contains : x ∈ chart.val.source
  branches : ℕ
  branches_le : branches ≤ X.dimension
  label : Fin branches ↪ Fin N
  component_equation : ∀ i : Fin N, ∀ y ∈ chart.val.source,
    y ∈ D i ↔ ∃ a : Fin branches, label a = i ∧
      chart.val y (Fin.castLE branches_le a) = 0

structure SimpleNormalCrossingDivisor (X : AnalyticManifold) where
  count : ℕ
  component : Fin count → Set X.space
  component_closed : ∀ i, IsClosed (component i)
  adapted : ∀ x : X.space, Nonempty (AdaptedChart component x)

def SimpleNormalCrossingDivisor.support {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : Set X.space := ⋃ i, D.component i

def SimpleNormalCrossingDivisor.openComplement {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : Opens X.space :=
  ⟨D.supportᶜ, (isClosed_iUnion_of_finite D.component_closed).isOpen_compl⟩

def SimpleNormalCrossingDivisor.inclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    TopCat.of D.openComplement ⟶ X.space :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Each boundary component is also a genuine algebraic closed immersion. -/
structure AlgebraicSNCDivisor (X : SmoothVariety) where
  analytic : SimpleNormalCrossingDivisor X.analytic
  componentScheme : Fin analytic.count → AlgebraicGeometry.Scheme
  immersion : ∀ i, componentScheme i ⟶ X.scheme
  closedImmersion : ∀ i, AlgebraicGeometry.IsClosedImmersion (immersion i)
  smooth : ∀ i, AlgebraicGeometry.Smooth (immersion i ≫ X.toBase)
  points_image : ∀ i (x : X.analytic.space), x ∈ analytic.component i ↔
    ∃ p : ComplexPoint (immersion i ≫ X.toBase),
      p.val ≫ immersion i = (X.points x).val

/-- Definition 4.1. Properness is part of compactification; no MHS conclusion
or filtered comparison theorem is assumed in this input structure. -/
structure GoodCompactification (U : SmoothVariety) where
  ambient : SmoothVariety
  proper : AlgebraicGeometry.IsProper ambient.toBase
  compact : CompactSpace ambient.analytic.space
  divisor : AlgebraicSNCDivisor ambient
  openEmbedding : VarietyMorphism U ambient
  algebraicOpenImmersion : AlgebraicGeometry.IsOpenImmersion openEmbedding.algebraic
  complementEquiv : U.analytic.space ≃ₜ divisor.analytic.openComplement
  inclusion_eq : ∀ x, openEmbedding.analyticMap x = (complementEquiv x).val

/-- Existence of a good compactification (Nagata plus resolution);
this is a statement, not a supplied field on a smooth variety. -/
theorem exists_goodCompactification (U : SmoothVariety) :
    Nonempty (GoodCompactification U) := by sorry

def localEquation {X : AnalyticManifold} {N : ℕ}
    {D : Fin N → Set X.space} {x} (c : AdaptedChart D x)
    (z : Coordinates X) : ℂ :=
  ∏ i : Fin c.branches, z (Fin.castLE c.branches_le i)

/-- A simple pole means multiplication by a local reduced equation of D extends
holomorphically. The derivative condition is imposed separately below. -/
def HasSimplePole {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ)
    (a : HolomorphicForm X (V ∩ D.openComplement) p) : Prop :=
  ∀ x ∈ V, ∃ c : AdaptedChart D.component x,
    ∃ b : HolomorphicForm X (V ∩ c.chart.val.source) p,
      ∀ z ∈ chartDomain X (V ∩ c.chart.val.source ∩ D.openComplement) c.chart,
        b.val c.chart z = localEquation c z • a.val c.chart z

private theorem hasSimplePole_zero {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) :
    HasSimplePole D V p 0 := by
  intro x hx
  let c := Classical.choice (D.adapted x)
  refine ⟨c, 0, ?_⟩
  intro z hz
  change (0 : Alt X p) = localEquation c z • (0 : Alt X p)
  ext v
  exact (smul_zero (localEquation c z) : localEquation c z • (0 : ℂ) = 0).symm

private theorem hasSimplePole_smul {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    (r : ℂ) {a : HolomorphicForm X (V ∩ D.openComplement) p}
    (ha : HasSimplePole D V p a) : HasSimplePole D V p (r • a) := by
  intro x hx
  obtain ⟨c, b, hb⟩ := ha x hx
  refine ⟨c, r • b, ?_⟩
  intro z hz
  change r • b.val c.chart z = localEquation c z • (r • a.val c.chart z)
  rw [hb z hz, smul_comm]

private theorem hasSimplePole_restrict {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {V W : Set X.space} (h : W ⊆ V) (p : ℕ)
    {a : HolomorphicForm X (V ∩ D.openComplement) p} (ha : HasSimplePole D V p a) :
    HasSimplePole D W p (formRestrict X (Set.inter_subset_inter_left _ h) p a) := by
  intro x hx
  obtain ⟨c, b, hb⟩ := ha x (h hx)
  refine ⟨c, formRestrict X (Set.inter_subset_inter_left _ h) p b, ?_⟩
  intro z hz
  have hzB : z ∈ chartDomain X (W ∩ c.chart.val.source) c.chart :=
    ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  have hzA : z ∈ chartDomain X (W ∩ D.openComplement) c.chart :=
    ⟨hz.1, interior_mono (show W ∩ c.chart.val.source ∩ D.openComplement ⊆
      W ∩ D.openComplement from fun y hy => ⟨hy.1.1, hy.2⟩) hz.2⟩
  have hzV : z ∈ chartDomain X (V ∩ c.chart.val.source ∩ D.openComplement) c.chart :=
    ⟨hz.1, interior_mono (Set.inter_subset_inter_left _
      (Set.inter_subset_inter_left _ h)) hz.2⟩
  change (if z ∈ chartDomain X (W ∩ c.chart.val.source) c.chart then b.val c.chart z else 0) =
    localEquation c z •
      (if z ∈ chartDomain X (W ∩ D.openComplement) c.chart then a.val c.chart z else 0)
  rw [if_pos hzB, if_pos hzA]
  exact hb z hzV

def logarithmicFormSubmodule {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) :
    Submodule ℂ (HolomorphicForm X (V ∩ D.openComplement) p) where
  carrier := {a | HasSimplePole D V p a ∧
    HasSimplePole D V (p+1) (formDerivative X (V ∩ D.openComplement) p a)}
  zero_mem' := by
    change HasSimplePole D V p 0 ∧
      HasSimplePole D V (p+1) (formDerivative X (V ∩ D.openComplement) p 0)
    rw [map_zero]
    exact ⟨hasSimplePole_zero D V p, hasSimplePole_zero D V (p+1)⟩
  add_mem' := by
    have hadd (k : ℕ) (a b : HolomorphicForm X (V ∩ D.openComplement) k)
        (ha : HasSimplePole D V k a) (hb : HasSimplePole D V k b) :
        HasSimplePole D V k (a+b) := by
      intro x hx
      obtain ⟨c,ac,hac⟩ := ha x hx
      obtain ⟨d,bd,hbd⟩ := hb x hx
      obtain ⟨q,hq,hqn,hqe⟩ := ChartEquationRatio.exists_ratio c.chart d.chart
        (fun j => Fin.castLE c.branches_le j) (fun j => Fin.castLE d.branches_le j)
        c.label d.label D.component x c.contains d.contains
        (fun j y hy => c.component_equation j y hy)
        (fun j y hy => d.component_equation j y hy)
      have hloc : ∀ᶠ y in nhds x, y ∈ c.chart.val.source ∧ y ∈ d.chart.val.source ∧
          AnalyticAt ℂ q (c.chart.val y) ∧
          localEquation c (c.chart.val y) = q (c.chart.val y) * localEquation d (d.chart.val y) := by
        have hcont := (c.chart.val.continuousAt c.contains).tendsto
        filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
          d.chart.val.open_source.mem_nhds d.contains,
          hcont.eventually (hq.eventually_analyticAt.and hqe)] with y hyc hyd hyq
        refine ⟨hyc,hyd,hyq.1,?_⟩
        simpa only [localEquation,c.chart.val.left_inv hyc] using hyq.2
      obtain ⟨O,hO,ho,hxo⟩ := eventually_nhds_iff.mp hloc
      let o : Opens X.space := ⟨O,ho⟩
      let e : AdaptedChart D.component x :=
        { chart := RestrictedAnalyticChart.chart c.chart o
          contains := by rw [RestrictedAnalyticChart.source]; exact ⟨c.contains,hxo⟩
          branches := c.branches
          branches_le := c.branches_le
          label := c.label
          component_equation := by
            intro j y hy
            rw [RestrictedAnalyticChart.source] at hy
            exact c.component_equation j y hy.1 }
      have hec : e.chart.val.source ⊆ c.chart.val.source := by
        intro y hy
        change y ∈ (RestrictedAnalyticChart.chart c.chart o).val.source at hy
        rw [RestrictedAnalyticChart.source] at hy
        exact hy.1
      have heo : e.chart.val.source ⊆ O := by
        intro y hy
        change y ∈ (RestrictedAnalyticChart.chart c.chart o).val.source at hy
        rw [RestrictedAnalyticChart.source] at hy
        exact hy.2
      have hed : e.chart.val.source ⊆ d.chart.val.source := fun y hy => (hO y (heo hy)).2.1
      let W : Set X.space := V ∩ e.chart.val.source
      have hWc : W ⊆ V ∩ c.chart.val.source := fun y hy => ⟨hy.1,hec hy.2⟩
      have hWd : W ⊆ V ∩ d.chart.val.source := fun y hy => ⟨hy.1,hed hy.2⟩
      let a' := formRestrict X hWc k ac
      let b' := formRestrict X hWd k bd
      have hWsource : W ⊆ c.chart.val.source := fun y hy => hec hy.2
      have hqa : ∀ y ∈ interior W, AnalyticAt ℂ q (c.chart.val y) := by
        intro y hy
        exact (hO y (heo (interior_subset hy).2)).2.2.1
      let bq := HolomorphicLocalScalarProduct.form c.chart hWsource q hqa b'
      refine ⟨e,a'+bq,?_⟩
      intro z hz
      let y := e.chart.val.symm z
      have hys : y ∈ e.chart.val.source := e.chart.val.map_target hz.1
      have hyc : y ∈ c.chart.val.source := hec hys
      have hyd : y ∈ d.chart.val.source := hed hys
      have hyv : y ∈ interior V :=
        interior_mono (show V ∩ e.chart.val.source ∩ D.openComplement ⊆ V from
          fun _ h => h.1.1) hz.2
      have hycomp : y ∈ D.openComplement := (interior_subset hz.2).2
      have hyA : y ∈ interior (V ∩ D.openComplement) := by
        rw [interior_inter,D.openComplement.isOpen.interior_eq]
        exact ⟨hyv,hycomp⟩
      have hyC : y ∈ interior (V ∩ c.chart.val.source) := by
        rw [interior_inter,c.chart.val.open_source.interior_eq]
        exact ⟨hyv,hyc⟩
      have hyD : y ∈ interior (V ∩ d.chart.val.source) := by
        rw [interior_inter,d.chart.val.open_source.interior_eq]
        exact ⟨hyv,hyd⟩
      have hzC : c.chart.val y ∈ chartDomain X (V ∩ c.chart.val.source ∩ D.openComplement) c.chart := by
        refine ⟨c.chart.val.map_source hyc,?_⟩
        change c.chart.val.symm (c.chart.val y) ∈ interior _
        rw [c.chart.val.left_inv hyc,interior_inter,D.openComplement.isOpen.interior_eq]
        exact ⟨hyC,hycomp⟩
      have hzD : d.chart.val y ∈ chartDomain X (V ∩ d.chart.val.source ∩ D.openComplement) d.chart := by
        refine ⟨d.chart.val.map_source hyd,?_⟩
        change d.chart.val.symm (d.chart.val y) ∈ interior _
        rw [d.chart.val.left_inv hyd,interior_inter,D.openComplement.isOpen.interior_eq]
        exact ⟨hyD,hycomp⟩
      have hez : e.chart.val y = z := e.chart.val.right_inv hz.1
      have hcz : c.chart.val y = z := hez
      have haeq := HolomorphicLocalScalarProduct.scalar_eq_in_chart ac a c.chart e.chart y
        hyC hyA hyc hys (localEquation c (c.chart.val y)) (hac _ hzC)
      have hbeq := HolomorphicLocalScalarProduct.scalar_eq_in_chart bd b d.chart e.chart y
        hyD hyA hyd hys (localEquation d (d.chart.val y)) (hbd _ hzD)
      rw [hez,hcz] at haeq
      rw [hez] at hbeq
      have hzW : z ∈ chartDomain X W e.chart :=
        ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
      have hratio := (hO y (heo hys)).2.2.2
      rw [hcz] at hratio
      change a'.val e.chart z + bq.val e.chart z =
        localEquation e z • (a.val e.chart z + b.val e.chart z)
      rw [HolomorphicLocalScalarProduct.formula c.chart hWsource q hqa b' e.chart z hzW]
      change (if z ∈ chartDomain X W e.chart then ac.val e.chart z else 0) +
        q (c.chart.val y) • (if z ∈ chartDomain X W e.chart then bd.val e.chart z else 0) = _
      rw [if_pos hzW,if_pos hzW,hcz,haeq,hbeq]
      change localEquation c z • a.val e.chart z +
        q z • (localEquation d (d.chart.val y) • b.val e.chart z) =
        localEquation c z • (a.val e.chart z + b.val e.chart z)
      apply ContinuousAlternatingMap.ext
      intro v
      change localEquation c z * a.val e.chart z v +
        q z * (localEquation d (d.chart.val y) * b.val e.chart z v) =
        localEquation c z * (a.val e.chart z v + b.val e.chart z v)
      rw [hratio]
      ring
    intro a b ha hb
    change HasSimplePole D V p (a+b) ∧
      HasSimplePole D V (p+1) (formDerivative X (V ∩ D.openComplement) p (a+b))
    rw [map_add]
    exact ⟨hadd p a b ha.1 hb.1,
      hadd (p+1) _ _ ha.2 hb.2⟩
  smul_mem' := by
    intro r a ha
    change HasSimplePole D V p (r • a) ∧
      HasSimplePole D V (p+1) (formDerivative X (V ∩ D.openComplement) p (r • a))
    rw [map_smul]
    exact ⟨hasSimplePole_smul D V p r ha.1, hasSimplePole_smul D V (p+1) r ha.2⟩

abbrev LogarithmicForm {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) : Type :=
  ↥(logarithmicFormSubmodule D V p)

instance logarithmicFormAddCommGroup {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) :
    AddCommGroup (LogarithmicForm D V p) :=
  Module.addCommMonoidToAddCommGroup ℂ

def logFormDerivative {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) :
    LogarithmicForm D V p →ₗ[ℂ] LogarithmicForm D V (p+1) where
  toFun a := ⟨formDerivative X (V ∩ D.openComplement) p a.val, by
    refine ⟨a.property.2, ?_⟩
    have h := LinearMap.congr_fun (formDerivative_squared X (V ∩ D.openComplement) p) a.val
    change formDerivative X (V ∩ D.openComplement) (p+1)
      (formDerivative X (V ∩ D.openComplement) p a.val) = 0 at h
    rw [h]
    exact hasSimplePole_zero D V (p+1+1)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (formDerivative X (V ∩ D.openComplement) p) a.val b.val
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul (formDerivative X (V ∩ D.openComplement) p) r a.val

def logFormRestrict {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {V W : Set X.space} (h : W ⊆ V) (p : ℕ) :
    LogarithmicForm D V p →ₗ[ℂ] LogarithmicForm D W p where
  toFun a := ⟨formRestrict X (Set.inter_subset_inter_left _ h) p a.val, by
    refine ⟨hasSimplePole_restrict D h p a.property.1, ?_⟩
    have hd := LinearMap.congr_fun
      (formDerivative_restrict X (Set.inter_subset_inter_left _ h) p) a.val
    change formDerivative X (W ∩ D.openComplement) p
        (formRestrict X (Set.inter_subset_inter_left _ h) p a.val) =
      formRestrict X (Set.inter_subset_inter_left _ h) (p+1)
        (formDerivative X (V ∩ D.openComplement) p a.val) at hd
    rw [hd]
    exact hasSimplePole_restrict D h (p+1) a.property.2⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (formRestrict X (Set.inter_subset_inter_left _ h) p) a.val b.val
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul (formRestrict X (Set.inter_subset_inter_left _ h) p) r a.val

def logFormPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (LogarithmicForm D V.unop p)
  map f := ModuleCat.ofHom (logFormRestrict D (leOfHom f.unop) p)
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
      then a.val.val e z else 0) = a.val.val e z
    by_cases hz : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
    · exact if_pos hz
    · exact (if_neg hz).trans (a.val.property.1.1 e z hz).symm
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X ((W.unop : Set X.space) ∩ D.openComplement) e
      then a.val.val e z else 0) =
      (if z ∈ chartDomain X ((W.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
          then a.val.val e z else 0) else 0)
    by_cases hz : z ∈ chartDomain X ((W.unop : Set X.space) ∩ D.openComplement) e
    · have hv : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e :=
        ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ (leOfHom g.unop)) hz.2⟩
      simp only [if_pos hz, if_pos hv]
    · simp only [if_neg hz]

def logarithmicFormSheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (logFormPresheaf D p)

def logDifferential {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    logarithmicFormSheaf D p ⟶ logarithmicFormSheaf D (p+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    { app := fun V => ModuleCat.ofHom (logFormDerivative D V.unop p)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        exact LinearMap.congr_fun
          (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p) a.val }

theorem logDifferential_squared {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    logDifferential D p ≫ logDifferential D (p+1) = 0 := by
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let H (q : ℕ) : (Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ := logFormPresheaf D q
  let δ (q : ℕ) : H q ⟶ H (q+1) :=
    { app := fun V => ModuleCat.ofHom (logFormDerivative D V.unop q)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        exact LinearMap.congr_fun
          (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) q) a.val }
  change F.map (δ p) ≫ F.map (δ (p+1)) = 0
  rw [← F.map_comp]
  have h : δ p ≫ δ (p+1) = (0 : H p ⟶ H (p+1+1)) := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_squared X ((V.unop : Set X.space) ∩ D.openComplement) p) a.val
  rw [h]
  exact F.map_zero _ _

def logarithmicDeRhamNat {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  CochainComplex.of (logarithmicFormSheaf D) (logDifferential D)
    (logDifferential_squared D)

def logarithmicDeRham {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex (ModuleSheaf ℂ X.space) ℤ := extendNat (logarithmicDeRhamNat D)

theorem logarithmicDeRham_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (logarithmicDeRham D).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)⟩

def logarithmicPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨logarithmicDeRham D, logarithmicDeRham_bounded D⟩

/-- The coordinate one-form dz_i/z_i; the numerator is the actual coordinate projection. -/
def dlogCoordinate (X : AnalyticManifold) (i : Fin X.dimension) (z : Coordinates X) :
    Alt X 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1)
    ((z i)⁻¹ • ContinuousLinearMap.proj i)

/-- Local expressions with at most m logarithmic factors. Their coefficients are
actual holomorphic forms, and wedge is the explicit alternating product above. -/
inductive LocalLogExpression {X : AnalyticManifold} {N : ℕ}
    {D : Fin N → Set X.space} {x} (c : AdaptedChart D x) (V : Set X.space) :
    ℕ → ℕ → Type
  | ordinary (p : ℕ) (a : HolomorphicForm X V p) : LocalLogExpression c V p 0
  | add {p m} : LocalLogExpression c V p m → LocalLogExpression c V p m →
      LocalLogExpression c V p m
  | scale {p m} (r : ℂ) : LocalLogExpression c V p m → LocalLogExpression c V p m
  | logFactor {p m} (i : Fin c.branches) :
      LocalLogExpression c V p m → LocalLogExpression c V (p+1) (m+1)
  | increase {p m} : LocalLogExpression c V p m → LocalLogExpression c V p (m+1)

def LocalLogExpression.evaluate {X : AnalyticManifold} {N : ℕ}
    {D : Fin N → Set X.space} {x} {c : AdaptedChart D x} {V : Set X.space} :
    ∀ {p m}, LocalLogExpression c V p m → Coordinates X → Alt X p
  | _, _, .ordinary _ a, z => a.val c.chart z
  | _, _, .add a b, z => a.evaluate z + b.evaluate z
  | _, _, .scale r a, z => r • a.evaluate z
  | _, _, .logFactor i a, z =>
      localWedge X (a.evaluate z) (dlogCoordinate X (Fin.castLE c.branches_le i) z)
  | _, _, .increase a, z => a.evaluate z

/-- W_m is generated locally by ordinary forms wedged with at most m dlog factors. -/
def LogWeightMembership {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) (m : ℤ)
    (a : LogarithmicForm D V p) : Prop :=
  if m < 0 then a = 0 else
    ∀ x ∈ V, ∃ c : AdaptedChart D.component x, ∃ O : Opens X.space,
      x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ e : LocalLogExpression c (V ∩ (O : Set X.space)) p m.toNat,
        ∀ z ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart,
          a.val.val c.chart z = e.evaluate z

section CodexLogWeightProofs
open Filter
open scoped Topology

namespace CodexLogExpressionOperations
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    {c : AdaptedChart D x} {V W : Set X.space}

private def restrict (h : W ⊆ V) : ∀ {p m}, LocalLogExpression c V p m → LocalLogExpression c W p m
  | _,_,.ordinary p a => .ordinary p (formRestrict X h p a)
  | _,_,.add a b => .add (restrict h a) (restrict h b)
  | _,_,.scale r a => .scale r (restrict h a)
  | _,_,.logFactor i a => .logFactor i (restrict h a)
  | _,_,.increase a => .increase (restrict h a)

private theorem restrict_evaluate (h : W ⊆ V) {p m} (a : LocalLogExpression c V p m)
    {z : Coordinates X} (hz : z ∈ chartDomain X W c.chart) :
    (restrict h a).evaluate z = a.evaluate z := by
  induction a with
  | ordinary p a =>
    change (if z ∈ chartDomain X W c.chart then a.val c.chart z else 0) = _
    exact if_pos hz
  | add a b ha hb => exact congrArg₂ (·+·) ha hb
  | scale r a ha => exact congrArg (r • ·) ha
  | logFactor i a ha => exact congrArg (fun t => localWedge X t _) ha
  | increase a ha => exact ha

private def regularRight (b : HolomorphicForm X V 1) :
    ∀ {p m}, LocalLogExpression c V p m → LocalLogExpression c V (p+1) m
  | _,_,.ordinary p a => .ordinary (p+1) (HolomorphicChartOperations.wedge a b)
  | _,_,.add a a' => .add (regularRight b a) (regularRight b a')
  | _,_,.scale r a => .scale r (regularRight b a)
  | _,_,.logFactor i a => .scale (-1) (.logFactor i (regularRight b a))
  | _,_,.increase a => .increase (regularRight b a)

private theorem regularRight_evaluate (b : HolomorphicForm X V 1) {p m}
    (a : LocalLogExpression c V p m) (z : Coordinates X) :
    (regularRight b a).evaluate z = localWedge X (a.evaluate z) (b.val c.chart z) := by
  induction a with
  | ordinary p a => rfl
  | add a a' ha ha' =>
    change (regularRight b a).evaluate z + (regularRight b a').evaluate z = _
    rw [ha,ha']
    simp only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq]
    exact (ComplexAlternatingWedge.wedge_add_left _ _ _).symm
  | scale r a ha =>
    change r • (regularRight b a).evaluate z = _
    rw [ha]
    simp only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq]
    exact (ComplexAlternatingWedge.wedge_smul_left r _ _).symm
  | logFactor i a ha =>
    change (-1 : ℂ) • localWedge X ((regularRight b a).evaluate z) _ = _
    rw [ha]
    ext v
    have hs := congrArg (fun t => t v)
      (HolomorphicChartOperations.wedge_right_swap (a.evaluate z)
        (dlogCoordinate X (Fin.castLE c.branches_le i) z) (b.val c.chart z))
    change (-1 : ℂ) *
      localWedge X (localWedge X (a.evaluate z) (b.val c.chart z))
        (dlogCoordinate X (Fin.castLE c.branches_le i) z) v = _
    change localWedge X (localWedge X (a.evaluate z)
      (dlogCoordinate X (Fin.castLE c.branches_le i) z)) (b.val c.chart z) v = - _ at hs
    exact (neg_one_mul _).trans hs.symm
  | increase a ha => exact ha

end CodexLogExpressionOperations

namespace CodexDlogChartChange
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold}

private theorem coordinate_value (i : Fin X.dimension) (z : Coordinates X) :
    DlogProductRule.value (fun w : Coordinates X => w i) z = dlogCoordinate X i z := by
  unfold DlogProductRule.value dlogCoordinate
  have hd : fderiv ℂ (fun w : Coordinates X => w i) z = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).hasFDerivAt.fderiv
  rw [hd]
  ext v
  rfl

private theorem coordinate_pullback (e f : Chart X) (i : Fin X.dimension) (z : Coordinates X)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source) :
    (dlogCoordinate X i (f.val (e.val.symm z))).compContinuousLinearMap
      (fderiv ℂ (fun w => f.val (e.val.symm w)) z) =
    DlogProductRule.value (fun w => f.val (e.val.symm w) i) z := by
  have ha := X.analytic_transition e.val e.property f.val f.property z hz
  ext v
  rw [DlogProductRule.apply_value,fderiv_apply ha.differentiableAt i]
  rfl

private theorem wedge_pullback {p q : ℕ} (a : Alt X p) (b : Alt X q)
    (L : Coordinates X →L[ℂ] Coordinates X) :
    (localWedge X a b).compContinuousLinearMap L =
      localWedge X (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  change localWedge X a b (fun i => L (v i)) =
    localWedge X (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) v
  rw [localWedge_apply,localWedge_apply]
  rfl

private theorem branch_regular {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    (c d : AdaptedChart D x) (j : Fin d.branches) :
    ∃ O : Opens X.space, x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      (O : Set X.space) ⊆ d.chart.val.source ∧
      ∃ b : HolomorphicForm X O 1, ∃ k : Option (Fin c.branches),
        ∀ z ∈ chartDomain X O c.chart,
          (∀ i : Fin c.branches, z (Fin.castLE c.branches_le i) ≠ 0) →
          (dlogCoordinate X (Fin.castLE d.branches_le j)
            (d.chart.val (c.chart.val.symm z))).compContinuousLinearMap
            (fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z) =
          match k with
          | none => b.val c.chart z
          | some i => dlogCoordinate X (Fin.castLE c.branches_le i) z + b.val c.chart z := by
  let q := fun z : Coordinates X => d.chart.val (c.chart.val.symm z) (Fin.castLE d.branches_le j)
  have hz0 : c.chart.val x ∈ c.chart.val.target ∩ c.chart.val.symm ⁻¹' d.chart.val.source := by
    refine ⟨c.chart.val.map_source c.contains,?_⟩
    change c.chart.val.symm (c.chart.val x) ∈ d.chart.val.source
    rw [c.chart.val.left_inv c.contains]
    exact d.contains
  have hq0 : AnalyticAt ℂ q (c.chart.val x) :=
    ChartEquationRatio.component_analytic c.chart d.chart
      (fun i => Fin.castLE d.branches_le i) _ hz0 j
  by_cases hj : d.chart.val x (Fin.castLE d.branches_le j) = 0
  · obtain ⟨i,hij,hi,u,hu,hun,hue⟩ := ChartBranchUnit.exists_unit c.chart d.chart
      (fun i => Fin.castLE c.branches_le i) (fun i => Fin.castLE d.branches_le i)
      c.label d.label D x c.contains d.contains c.component_equation d.component_equation j hj
    have hloc : ∀ᶠ y in nhds x,
        y ∈ c.chart.val.source ∧ y ∈ d.chart.val.source ∧
          AnalyticAt ℂ u (c.chart.val y) ∧ u (c.chart.val y) ≠ 0 ∧
            q =ᶠ[nhds (c.chart.val y)] (fun z => z (Fin.castLE c.branches_le i) * u z) := by
      have hc := (c.chart.val.continuousAt c.contains).tendsto
      filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
        d.chart.val.open_source.mem_nhds d.contains,
        hc.eventually (hu.eventually_analyticAt.and
          ((hu.continuousAt.eventually_ne hun).and hue.eventuallyEq_nhds))] with y hyc hyd hy
      exact ⟨hyc,hyd,hy.1,hy.2.1,hy.2.2⟩
    obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hloc
    let O : Opens X.space := ⟨U,ho⟩
    have hc : (O : Set X.space) ⊆ c.chart.val.source := fun y hy => (hU y hy).1
    have hd : (O : Set X.space) ⊆ d.chart.val.source := fun y hy => (hU y hy).2.1
    have hau : ∀ y ∈ interior (O : Set X.space), AnalyticAt ℂ u (c.chart.val y) :=
      fun y hy => (hU y (interior_subset hy)).2.2.1
    have hnu : ∀ y ∈ interior (O : Set X.space), u (c.chart.val y) ≠ 0 :=
      fun y hy => (hU y (interior_subset hy)).2.2.2.1
    refine ⟨O,hx,hc,hd,HolomorphicChartOperations.dlog c.chart hc u hau hnu,some i,?_⟩
    intro z hz hn
    have hy : c.chart.val.symm z ∈ O := interior_subset hz.2
    have he := (hU _ hy).2.2.2.2
    have hu' : AnalyticAt ℂ u z := by
      simpa only [c.chart.val.right_inv hz.1] using hau _ hz.2
    have hn' : u z ≠ 0 := by
      simpa only [c.chart.val.right_inv hz.1] using hnu _ hz.2
    have he' : q =ᶠ[nhds z] (fun w => w (Fin.castLE c.branches_le i) * u w) := by
      simpa only [c.chart.val.right_inv hz.1] using he
    rw [coordinate_pullback c.chart d.chart _ z ⟨hz.1,hd hy⟩,
      DlogProductRule.congr he',DlogProductRule.mul (fun w : Coordinates X => w (Fin.castLE c.branches_le i)) u z
        (ContinuousLinearMap.proj _ : Coordinates X →L[ℂ] ℂ).differentiableAt
        hu'.differentiableAt (hn i) hn',coordinate_value,
      HolomorphicChartOperations.dlog_formula _ _ _ _ _ z hz]
    rfl
  · have hqn : q (c.chart.val x) ≠ 0 := by
      dsimp only [q]
      rw [c.chart.val.left_inv c.contains]
      exact hj
    have hloc : ∀ᶠ y in nhds x,
        y ∈ c.chart.val.source ∧ y ∈ d.chart.val.source ∧
          AnalyticAt ℂ q (c.chart.val y) ∧ q (c.chart.val y) ≠ 0 := by
      have hc := (c.chart.val.continuousAt c.contains).tendsto
      filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
        d.chart.val.open_source.mem_nhds d.contains,
        hc.eventually (hq0.eventually_analyticAt.and (hq0.continuousAt.eventually_ne hqn))] with y hyc hyd hy
      exact ⟨hyc,hyd,hy.1,hy.2⟩
    obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hloc
    let O : Opens X.space := ⟨U,ho⟩
    have hc : (O : Set X.space) ⊆ c.chart.val.source := fun y hy => (hU y hy).1
    have hd : (O : Set X.space) ⊆ d.chart.val.source := fun y hy => (hU y hy).2.1
    have haq : ∀ y ∈ interior (O : Set X.space), AnalyticAt ℂ q (c.chart.val y) :=
      fun y hy => (hU y (interior_subset hy)).2.2.1
    have hnq : ∀ y ∈ interior (O : Set X.space), q (c.chart.val y) ≠ 0 :=
      fun y hy => (hU y (interior_subset hy)).2.2.2
    refine ⟨O,hx,hc,hd,HolomorphicChartOperations.dlog c.chart hc q haq hnq,none,?_⟩
    intro z hz hn
    rw [coordinate_pullback c.chart d.chart _ z ⟨hz.1,hd (interior_subset hz.2)⟩,
      HolomorphicChartOperations.dlog_formula _ _ _ _ _ z hz]
    rfl

end CodexDlogChartChange

namespace CodexLogChartTransfer
open MixedHodge.PetersSteenbrink.Ch04 CodexLogExpressionOperations
variable {X : AnalyticManifold}

private theorem domain_mono {U V : Set X.space} (h : U ⊆ V) {c : Chart X}
    {z : Coordinates X} (hz : z ∈ chartDomain X U c) : z ∈ chartDomain X V c :=
  ⟨hz.1,interior_mono h hz.2⟩

private theorem transfer (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c d : AdaptedChart D.component x) {V : Set X.space} {p m : ℕ}
    (a : LocalLogExpression d V p m) :
    ∃ O : Opens X.space, x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      (O : Set X.space) ⊆ d.chart.val.source ∧
      ∃ b : LocalLogExpression c (V ∩ (O : Set X.space)) p m,
        ∀ z ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart,
          b.evaluate z = (a.evaluate (d.chart.val (c.chart.val.symm z))).compContinuousLinearMap
            (fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z) := by
  induction a with
  | ordinary p a =>
    let O : Opens X.space := ⟨c.chart.val.source,c.chart.val.open_source⟩ ⊓
      ⟨d.chart.val.source,d.chart.val.open_source⟩
    refine ⟨O,⟨c.contains,d.contains⟩,Set.inter_subset_left,Set.inter_subset_right,
      .ordinary p (formRestrict X Set.inter_subset_left p a),?_⟩
    intro z hz
    have hzW := domain_mono Set.inter_subset_left hz
    have hy := interior_mono (show (V ∩ (O : Set X.space)) ∩ D.openComplement ⊆ V from
      fun y hy => hy.1.1) hz.2
    have hyO : c.chart.val.symm z ∈ O := (interior_subset hz.2).1.2
    ext v
    change (if z ∈ chartDomain X (V ∩ (O : Set X.space)) c.chart then a.val c.chart z else 0) v = _
    rw [if_pos hzW]
    change a.val c.chart z v = a.val d.chart (d.chart.val (c.chart.val.symm z))
      (fun i => fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z (v i))
    have he := a.property.1.2 c.chart d.chart (c.chart.val.symm z) hy
      (c.chart.val.map_target hz.1) hyO.2 v
    simpa only [c.chart.val.right_inv hz.1] using he
  | add a a' ha ha' =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    obtain ⟨O',hx',hc',hd',b',hb'⟩ := ha'
    let U := O ⊓ O'
    have h : V ∩ (U : Set X.space) ⊆ V ∩ (O : Set X.space) := fun y hy => ⟨hy.1,hy.2.1⟩
    have h' : V ∩ (U : Set X.space) ⊆ V ∩ (O' : Set X.space) := fun y hy => ⟨hy.1,hy.2.2⟩
    refine ⟨U,⟨hx,hx'⟩,(fun y hy => hc hy.1),(fun y hy => hd hy.1),
      .add (restrict h b) (restrict h' b'),?_⟩
    intro z hz
    have hzU := domain_mono Set.inter_subset_left hz
    have hzO := domain_mono (Set.inter_subset_inter_left _ h) hz
    have hzO' := domain_mono (Set.inter_subset_inter_left _ h') hz
    change (restrict h b).evaluate z + (restrict h' b').evaluate z = _
    rw [restrict_evaluate h b hzU,restrict_evaluate h' b' hzU,hb z hzO,hb' z hzO']
    ext v
    rfl
  | scale r a ha =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    refine ⟨O,hx,hc,hd,.scale r b,?_⟩
    intro z hz
    change r • b.evaluate z = _
    rw [hb z hz]
    ext v
    rfl
  | increase a ha =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    exact ⟨O,hx,hc,hd,.increase b,hb⟩
  | logFactor j a ha =>
    obtain ⟨O,hx,hc,hd,b,hb⟩ := ha
    obtain ⟨O',hx',hc',hd',β,k,hβ⟩ := CodexDlogChartChange.branch_regular c d j
    let U := O ⊓ O'
    have h : V ∩ (U : Set X.space) ⊆ V ∩ (O : Set X.space) := fun y hy => ⟨hy.1,hy.2.1⟩
    have h' : V ∩ (U : Set X.space) ⊆ (O' : Set X.space) := fun y hy => hy.2.2
    let b' := restrict h b
    let β' := formRestrict X h' 1 β
    have he : ∀ z ∈ chartDomain X ((V ∩ (U : Set X.space)) ∩ D.openComplement) c.chart,
        b'.evaluate z = (a.evaluate (d.chart.val (c.chart.val.symm z))).compContinuousLinearMap
          (fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z) := by
      intro z hz
      exact (restrict_evaluate h b (domain_mono Set.inter_subset_left hz)).trans
        (hb z (domain_mono (Set.inter_subset_inter_left _ h) hz))
    have hβ' : ∀ z ∈ chartDomain X ((V ∩ (U : Set X.space)) ∩ D.openComplement) c.chart,
        (dlogCoordinate X (Fin.castLE d.branches_le j)
          (d.chart.val (c.chart.val.symm z))).compContinuousLinearMap
          (fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z) =
        match k with
        | none => β'.val c.chart z
        | some i => dlogCoordinate X (Fin.castLE c.branches_le i) z + β'.val c.chart z := by
      intro z hz
      have hzW := domain_mono Set.inter_subset_left hz
      have hzO' := domain_mono (fun y hy => h' hy.1) hz
      have hn (i : Fin c.branches) : z (Fin.castLE c.branches_le i) ≠ 0 := by
        intro hi
        have hy : c.chart.val.symm z ∈ D.component (c.label i) :=
          (c.component_equation (c.label i) _ (c.chart.val.map_target hz.1)).2
            ⟨i,rfl,by simpa only [c.chart.val.right_inv hz.1] using hi⟩
        exact (interior_subset hz.2).2 (Set.mem_iUnion.2 ⟨c.label i,hy⟩)
      have hval : β'.val c.chart z = β.val c.chart z := if_pos hzW
      rw [hval]
      cases k <;> simpa only using hβ z hzO' hn
    cases k with
    | none =>
      refine ⟨U,⟨hx,hx'⟩,(fun y hy => hc hy.1),(fun y hy => hd hy.1),
        .increase (regularRight β' b'),?_⟩
      intro z hz
      change (regularRight β' b').evaluate z = _
      rw [regularRight_evaluate,he z hz]
      change _ = (localWedge X (a.evaluate _) _).compContinuousLinearMap _
      rw [CodexDlogChartChange.wedge_pullback,hβ' z hz]
    | some i =>
      refine ⟨U,⟨hx,hx'⟩,(fun y hy => hc hy.1),(fun y hy => hd hy.1),
        .add (.logFactor i b') (.increase (regularRight β' b')),?_⟩
      intro z hz
      change localWedge X (b'.evaluate z) _ + (regularRight β' b').evaluate z = _
      rw [regularRight_evaluate,he z hz]
      change _ = (localWedge X (a.evaluate _) _).compContinuousLinearMap _
      rw [CodexDlogChartChange.wedge_pullback,hβ' z hz]
      simp only [HolomorphicChartOperations.wedge_eq]
      exact (ComplexAlternatingWedge.wedge_add_right _ _ _).symm

end CodexLogChartTransfer

namespace CodexLogWeightClosure
open MixedHodge.PetersSteenbrink.Ch04 CodexLogExpressionOperations CodexLogChartTransfer
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (m : ℤ)

private theorem zero : LogWeightMembership D V p m 0 := by
  rw [LogWeightMembership]
  split_ifs with hm
  · rfl
  intro x hx
  let c := Classical.choice (D.adapted x)
  let O : Opens X.space := ⟨c.chart.val.source,c.chart.val.open_source⟩
  refine ⟨c,O,c.contains,Set.Subset.rfl,?_⟩
  have he : ∀ n : ℕ, ∃ e : LocalLogExpression c (V ∩ (O : Set X.space)) p n,
      ∀ z, e.evaluate z = 0 := by
    intro n
    induction n with
    | zero => exact ⟨.ordinary p 0,fun z => rfl⟩
    | succ n ih =>
      obtain ⟨e,he⟩ := ih
      exact ⟨.increase e,he⟩
  obtain ⟨e,he⟩ := he m.toNat
  exact ⟨e,fun z hz => (he z).symm⟩

private theorem smul (r : ℂ) {a : LogarithmicForm D V p}
    (ha : LogWeightMembership D V p m a) : LogWeightMembership D V p m (r • a) := by
  rw [LogWeightMembership] at ha ⊢
  split_ifs at ha ⊢ with hm
  · rw [ha,smul_zero]
  intro x hx
  obtain ⟨c,O,hxO,hc,e,he⟩ := ha x hx
  refine ⟨c,O,hxO,hc,.scale r e,?_⟩
  intro z hz
  change r • a.val.val c.chart z = r • e.evaluate z
  rw [he z hz]

private theorem add {a b : LogarithmicForm D V p}
    (ha : LogWeightMembership D V p m a) (hb : LogWeightMembership D V p m b) :
    LogWeightMembership D V p m (a+b) := by
  rw [LogWeightMembership] at ha hb ⊢
  split_ifs at ha hb ⊢ with hm
  · rw [ha,hb,add_zero]
  intro x hx
  obtain ⟨c,O,hxO,hc,e,he⟩ := ha x hx
  obtain ⟨d,O',hxO',hd,e',he'⟩ := hb x hx
  obtain ⟨T,hxT,hTc,hTd,e'',he''⟩ := transfer D c d e'
  let U := (O ⊓ O') ⊓ T
  have h1 : V ∩ (U : Set X.space) ⊆ V ∩ (O : Set X.space) :=
    fun y hy => ⟨hy.1,hy.2.1.1⟩
  have h2 : V ∩ (U : Set X.space) ⊆ (V ∩ (O' : Set X.space)) ∩ (T : Set X.space) :=
    fun y hy => ⟨⟨hy.1,hy.2.1.2⟩,hy.2.2⟩
  refine ⟨c,U,⟨⟨hxO,hxO'⟩,hxT⟩,(fun y hy => hc hy.1.1),
    .add (restrict h1 e) (restrict h2 e''),?_⟩
  intro z hz
  have hzU := domain_mono Set.inter_subset_left hz
  have hz1 := domain_mono (Set.inter_subset_inter_left _ h1) hz
  have hz2 := domain_mono (Set.inter_subset_inter_left _ h2) hz
  change a.val.val c.chart z + b.val.val c.chart z =
    (restrict h1 e).evaluate z + (restrict h2 e'').evaluate z
  rw [restrict_evaluate h1 e hzU,restrict_evaluate h2 e'' hzU,← he z hz1,he'' z hz2]
  congr 1
  let y := c.chart.val.symm z
  have hyd : y ∈ d.chart.val.source := hTd (interior_subset hz.2).1.2.2
  have hy : y ∈ interior ((V ∩ (O' : Set X.space)) ∩ D.openComplement) :=
    interior_mono (show (V ∩ (U : Set X.space)) ∩ D.openComplement ⊆
      (V ∩ (O' : Set X.space)) ∩ D.openComplement from
      fun y hy => ⟨⟨hy.1.1,hy.1.2.1.2⟩,hy.2⟩) hz.2
  have hz' : d.chart.val y ∈ chartDomain X ((V ∩ (O' : Set X.space)) ∩ D.openComplement) d.chart := by
    refine ⟨d.chart.val.map_source hyd,?_⟩
    change d.chart.val.symm (d.chart.val y) ∈ interior ((V ∩ (O' : Set X.space)) ∩ D.openComplement)
    rw [d.chart.val.left_inv hyd]
    exact hy
  rw [← he' _ hz']
  ext v
  change b.val.val c.chart z v = b.val.val d.chart (d.chart.val y)
    (fun i => fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z (v i))
  have heq := b.val.property.1.2 c.chart d.chart y
    (interior_mono (show (V ∩ (U : Set X.space)) ∩ D.openComplement ⊆
      V ∩ D.openComplement from fun y hy => ⟨hy.1.1,hy.2⟩) hz.2)
    (c.chart.val.map_target hz.1) hyd v
  dsimp only [y] at heq
  simpa only [c.chart.val.right_inv hz.1] using heq

private theorem restriction {W : Set X.space} (h : W ⊆ V) {a : LogarithmicForm D V p}
    (ha : LogWeightMembership D V p m a) :
    LogWeightMembership D W p m (logFormRestrict D h p a) := by
  rw [LogWeightMembership] at ha ⊢
  split_ifs at ha ⊢ with hm
  · rw [ha,map_zero]
  intro x hx
  obtain ⟨c,O,hxO,hc,e,he⟩ := ha x (h hx)
  have h' : W ∩ (O : Set X.space) ⊆ V ∩ (O : Set X.space) := Set.inter_subset_inter_left _ h
  refine ⟨c,O,hxO,hc,restrict h' e,?_⟩
  intro z hz
  have hzO := domain_mono Set.inter_subset_left hz
  have hzW := domain_mono (show (W ∩ (O : Set X.space)) ∩ D.openComplement ⊆
    W ∩ D.openComplement from fun y hy => ⟨hy.1.1,hy.2⟩) hz
  change (if z ∈ chartDomain X (W ∩ D.openComplement) c.chart then a.val.val c.chart z else 0) = _
  rw [if_pos hzW,restrict_evaluate h' e hzO]
  exact he z (domain_mono (Set.inter_subset_inter_left _ h') hz)

end CodexLogWeightClosure

end CodexLogWeightProofs

def logWeightSubmodule {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (m : ℤ) : Submodule ℂ (LogarithmicForm D V p) where
  carrier := {a | LogWeightMembership D V p m a}
  zero_mem' := by exact CodexLogWeightClosure.zero D V p m
  add_mem' := by
    intro a b ha hb
    exact CodexLogWeightClosure.add D V p m ha hb
  smul_mem' := by exact fun r _ ha => CodexLogWeightClosure.smul D V p m r ha

/-- Construction of the weight subcomplex from the sheafification of the
sectionwise log-weight submodules. This existence statement specifies its terms,
rather than adding a filtered quasi-isomorphism as a structural axiom. -/
instance logWeightAddCommGroup {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) (m : ℤ) :
    AddCommGroup ↥(logWeightSubmodule D V p m) :=
  Module.addCommMonoidToAddCommGroup ℂ

def logWeightPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p : ℕ) (m : ℤ) : TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (logWeightSubmodule D V.unop p m)
  map f := ModuleCat.ofHom
    { toFun := fun a => ⟨logFormRestrict D (leOfHom f.unop) p a.val, by
        exact CodexLogWeightClosure.restriction D _ p m (leOfHom f.unop) a.property⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        exact map_add (logFormRestrict D (leOfHom f.unop) p) a.val b.val
      map_smul' := by
        intro r a
        apply Subtype.ext
        exact map_smul (logFormRestrict D (leOfHom f.unop) p) r a.val }
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((logFormPresheaf D p).map_id V) a.val
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((logFormPresheaf D p).map_comp f g) a.val

def logWeightSheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p : ℕ) (m : ℤ) : ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (logWeightPresheaf D p m)

def logWeightSheafInclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) (m : ℤ) :
    logWeightSheaf D p m ⟶ logarithmicFormSheaf D p :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    { app := fun V => ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        rfl }

def degreeImage {R : Type} [CommRing R] {T : TopCat}
    {C : CochainComplex (ModuleSheaf R T) ℤ} (S : Subobject C) (n : ℤ) :
    Subobject (C.X n) := imageSubobject (S.arrow.f n)

def logarithmicTermIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (p : ℕ) : (logarithmicDeRham D).X (p : ℤ) ≅ logarithmicFormSheaf D p :=
  (logarithmicDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl

section CodexLogWeightDifferentialProofs
open HomologicalComplex

namespace CodexLocalLogExpressionDifferential
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
    {c : AdaptedChart D.component x} {V : Set X.space}

private theorem coordinate_ne (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ∩ D.openComplement) c.chart) (i : Fin c.branches) :
    z (Fin.castLE c.branches_le i) ≠ 0 := by
  intro hi
  have hy : c.chart.val.symm z ∈ D.component (c.label i) :=
    (c.component_equation (c.label i) _ (c.chart.val.map_target hz.1)).2
      ⟨i,rfl,by simpa only [c.chart.val.right_inv hz.1] using hi⟩
  exact (interior_subset hz.2).2 (Set.mem_iUnion.2 ⟨c.label i,hy⟩)

private theorem dlog_analytic (i : Fin X.dimension) (z : Coordinates X) (hi : z i ≠ 0) :
    AnalyticAt ℂ (dlogCoordinate X i) z := by
  let l : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h : AnalyticAt ℂ (fun w : Coordinates X => (w i)⁻¹) z :=
    (l.analyticAt z).inv hi
  have h' := h.smul (show AnalyticAt ℂ (fun _ : Coordinates X => RightWedgeAlternatize.one l) z from analyticAt_const)
  convert h' using 1
  funext w
  ext v
  rfl

private theorem analytic {p m : ℕ} (a : LocalLogExpression c V p m) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ∩ D.openComplement) c.chart) : AnalyticAt ℂ a.evaluate z := by
  induction a with
  | ordinary p a =>
    exact a.property.2 c.chart z ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  | add a b ha hb => exact ha.add hb
  | scale r a ha =>
    change AnalyticAt ℂ (r • a.evaluate) z
    exact ha.const_smul (c := r)
  | increase a ha => exact ha
  | logFactor i a ha =>
    have hd := dlog_analytic (Fin.castLE c.branches_le i) z (coordinate_ne z hz i)
    simpa only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq] using
      (ComplexAlternatingWedge.analyticAt _ _ (a.evaluate z,dlogCoordinate X (Fin.castLE c.branches_le i) z)).comp₂ ha hd

private def derivative : ∀ {p m}, LocalLogExpression c V p m → LocalLogExpression c V (p+1) m
  | _,_,.ordinary p a => .ordinary (p+1) (formDerivative X V p a)
  | _,_,.add a b => .add (derivative a) (derivative b)
  | _,_,.scale r a => .scale r (derivative a)
  | _,_,.logFactor i a => .logFactor i (derivative a)
  | _,_,.increase a => .increase (derivative a)

private theorem derivative_evaluate {p m : ℕ} (a : LocalLogExpression c V p m) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ∩ D.openComplement) c.chart) :
    (derivative a).evaluate z = extDeriv a.evaluate z := by
  induction a with
  | ordinary p a =>
    change (if z ∈ chartDomain X V c.chart then extDeriv (a.val c.chart) z else 0) = _
    exact if_pos ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  | add a b ha hb =>
    change (derivative a).evaluate z + (derivative b).evaluate z = _
    rw [ha,hb]
    exact (extDeriv_fun_add (analytic a z hz).differentiableAt (analytic b z hz).differentiableAt).symm
  | scale r a ha =>
    change r • (derivative a).evaluate z = _
    rw [ha]
    change r • extDeriv a.evaluate z = extDeriv (r • a.evaluate) z
    exact (extDeriv_smul r a.evaluate).symm
  | increase a ha => exact ha
  | logFactor i a ha =>
    let l : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.castLE c.branches_le i)
    have he (w : Coordinates X) : dlogCoordinate X (Fin.castLE c.branches_le i) w =
        (l w)⁻¹ • RightWedgeAlternatize.one l := by ext v; rfl
    have hd := ScalarWedgeDifferential.right_inverse l a.evaluate z
      (analytic a z hz).differentiableAt (coordinate_ne z hz i)
    change localWedge X ((derivative a).evaluate z) (dlogCoordinate X (Fin.castLE c.branches_le i) z) = _
    rw [ha]
    simpa only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq,he] using hd.symm

end CodexLocalLogExpressionDifferential

namespace CodexLogWeightDifferentialClosure
open MixedHodge.PetersSteenbrink.Ch04 CodexLocalLogExpressionDifferential
variable {X : AnalyticManifold}

private theorem membership (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) (m : ℤ)
    {a : LogarithmicForm D V p} (ha : LogWeightMembership D V p m a) :
    LogWeightMembership D V (p+1) m (logFormDerivative D V p a) := by
  rw [LogWeightMembership] at ha ⊢
  split_ifs at ha ⊢ with hm
  · rw [ha,map_zero]
  intro x hx
  obtain ⟨c,O,hxO,hc,e,he⟩ := ha x hx
  refine ⟨c,O,hxO,hc,derivative e,?_⟩
  intro z hz
  have hzV : z ∈ chartDomain X (V ∩ D.openComplement) c.chart :=
    ⟨hz.1,interior_mono (show (V ∩ (O : Set X.space)) ∩ D.openComplement ⊆
      V ∩ D.openComplement from fun y hy => ⟨hy.1.1,hy.2⟩) hz.2⟩
  have heq : a.val.val c.chart =ᶠ[nhds z] e.evaluate := by
    filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
    exact he w hw
  rw [derivative_evaluate e z hz]
  change (if z ∈ chartDomain X (V ∩ D.openComplement) c.chart then
    extDeriv (a.val.val c.chart) z else 0) = _
  rw [if_pos hzV]
  exact heq.extDeriv_eq

end CodexLogWeightDifferentialClosure

namespace CodexLogWeightSubcomplexProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℤ)

private def sections (V : Set X.space) (p : ℕ) :
    logWeightSubmodule D V p m →ₗ[ℂ] logWeightSubmodule D V (p+1) m where
  toFun a := ⟨logFormDerivative D V p a.val,CodexLogWeightDifferentialClosure.membership D V p m a.property⟩
  map_add' a b := Subtype.ext (map_add (logFormDerivative D V p) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (logFormDerivative D V p) r a.val)

private def presheafD (p : ℕ) : logWeightPresheaf D p m ⟶ logWeightPresheaf D (p+1) m where
  app V := ModuleCat.ofHom (sections D m V.unop p)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p) a.val.val

private def sheafD (p : ℕ) : logWeightSheaf D p m ⟶ logWeightSheaf D (p+1) m :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map (presheafD D m p)

private theorem squared (p : ℕ) : sheafD D m p ≫ sheafD D m (p+1) = 0 := by
  letI : HasZeroMorphisms (TopCat.Presheaf (ModuleCat ℂ) X.space) :=
    inferInstanceAs (HasZeroMorphisms ((Opens X.space)ᵒᵖ ⥤ ModuleCat ℂ))
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  change F.map (presheafD D m p) ≫ F.map (presheafD D m (p+1)) = 0
  rw [← Functor.map_comp]
  have h : presheafD D m p ≫ presheafD D m (p+1) = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    exact LinearMap.congr_fun (formDerivative_squared X
      ((V.unop : Set X.space) ∩ D.openComplement) p) a.val.val
  rw [h]
  exact F.map_zero _ _

private def natComplex : CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  CochainComplex.of (fun p => logWeightSheaf D p m) (sheafD D m) (squared D m)

private def natInclusion : natComplex D m ⟶ logarithmicDeRhamNat D :=
  CochainComplex.ofHom (fun p => logWeightSheafInclusion D p m) (by
    intro p
    simp only [natComplex,logarithmicDeRhamNat,CochainComplex.of_d]
    dsimp only [logWeightSheafInclusion,sheafD,logDifferential]
    rw [← Functor.map_comp,← Functor.map_comp]
    congr 1
    )

private def inclusion : extendNat (natComplex D m) ⟶ logarithmicDeRham D :=
  HomologicalComplex.extendMap (natInclusion D m) ComplexShape.embeddingUpNat

private theorem original_statement :
    ∃ S : Subobject (logarithmicDeRham D),
      ∀ p : ℕ, imageSubobject (S.arrow.f p ≫ (logarithmicTermIso D p).hom) =
        imageSubobject (logWeightSheafInclusion D p m) := by
  obtain ⟨S,hS⟩ := CochainImageSubcomplex.exists_image (inclusion D m)
  refine ⟨S,?_⟩
  intro p
  rw [CochainImageSubcomplex.image_postcomp,hS,← CochainImageSubcomplex.image_postcomp]
  have he : (inclusion D m).f (p : ℤ) =
      ((natComplex D m).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
        (natInclusion D m).f p ≫ (logarithmicTermIso D p).inv := by
    exact HomologicalComplex.extendMap_f (natInclusion D m) ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
  rw [he]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact imageSubobject_iso_comp _ _

end CodexLogWeightSubcomplexProof

end CodexLogWeightDifferentialProofs

theorem exists_logWeightSubcomplex {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    ∃ S : Subobject (logarithmicDeRham D),
      ∀ p : ℕ, imageSubobject (S.arrow.f p ≫ (logarithmicTermIso D p).hom) =
        imageSubobject (logWeightSheafInclusion D p m) := by 
  exact CodexLogWeightSubcomplexProof.original_statement D m

def logWeightSubcomplex {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℤ) :
    Subobject (logarithmicDeRham D) :=
  Classical.choose (exists_logWeightSubcomplex D m)

theorem exists_stupidSubcomplex {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex (ModuleSheaf R T) ℤ) (p : ℤ) :
    ∃ S : Subobject C, ∀ n : ℤ,
      (p ≤ n → IsIso (S.arrow.f n)) ∧
      (n < p → IsZero ((S : CochainComplex (ModuleSheaf R T) ℤ).X n)) := by
  exact CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex C p

def stupidSubcomplex {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex (ModuleSheaf R T) ℤ) (p : ℤ) : Subobject C :=
  Classical.choose (exists_stupidSubcomplex C p)

section CodexLogWeightOrderProofs

namespace CodexLogWeightOrderProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
variable {X : AnalyticManifold}

private def raise {N : ℕ} {D : Fin N → Set X.space} {x : X.space} {c : AdaptedChart D x}
    {V : Set X.space} {p m : ℕ} (a : LocalLogExpression c V p m) :
    ∀ n : ℕ, LocalLogExpression c V p (m+n)
  | 0 => a
  | n+1 => .increase (raise a n)

private theorem raise_evaluate {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    {c : AdaptedChart D x} {V : Set X.space} {p m : ℕ}
    (a : LocalLogExpression c V p m) (n : ℕ) (z : Coordinates X) :
    (raise a n).evaluate z = a.evaluate z := by
  induction n with
  | zero => rfl
  | succ n hn => exact hn

private theorem membership_mono (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    {m n : ℤ} (h : m ≤ n) {a : LogarithmicForm D V p} (ha : LogWeightMembership D V p m a) :
    LogWeightMembership D V p n a := by
  by_cases hm : m < 0
  · rw [LogWeightMembership,if_pos hm] at ha
    rw [ha]
    exact (logWeightSubmodule D V p n).zero_mem
  have hn : ¬ n < 0 := by omega
  rw [LogWeightMembership,if_neg hm] at ha
  rw [LogWeightMembership,if_neg hn]
  intro x hx
  obtain ⟨c,O,hxO,hc,e,he⟩ := ha x hx
  have hnat : m.toNat ≤ n.toNat := Int.toNat_le_toNat h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hnat
  have ee : ∃ f : LocalLogExpression c (V ∩ (O : Set X.space)) p n.toNat,
      ∀ z, f.evaluate z = e.evaluate z := by
    rw [hk]
    exact ⟨raise e k,raise_evaluate e k⟩
  obtain ⟨f,hf⟩ := ee
  exact ⟨c,O,hxO,hc,f,fun z hz => (he z hz).trans (hf z).symm⟩

private theorem negative (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    (m : ℤ) (hm : m < 0) : logWeightSubmodule D V p m = ⊥ := by
  ext a
  change LogWeightMembership D V p m a ↔ a ∈ (⊥ : Submodule ℂ (LogarithmicForm D V p))
  rw [LogWeightMembership,if_pos hm,Submodule.mem_bot]

private def presheafMap (D : SimpleNormalCrossingDivisor X) (p : ℕ) {m n : ℤ} (h : m ≤ n) :
    logWeightPresheaf D p m ⟶ logWeightPresheaf D p n where
  app V := ModuleCat.ofHom
    { toFun := fun a => ⟨a.val,membership_mono D V.unop p h a.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

private def sheafMap (D : SimpleNormalCrossingDivisor X) (p : ℕ) {m n : ℤ} (h : m ≤ n) :
    logWeightSheaf D p m ⟶ logWeightSheaf D p n :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map (presheafMap D p h)

private theorem sheafMap_inclusion (D : SimpleNormalCrossingDivisor X) (p : ℕ) {m n : ℤ} (h : m ≤ n) :
    sheafMap D p h ≫ logWeightSheafInclusion D p n = logWeightSheafInclusion D p m := by
  dsimp only [sheafMap,logWeightSheafInclusion]
  rw [← Functor.map_comp]
  congr 1

private theorem term_images_mono (D : SimpleNormalCrossingDivisor X) (p : ℕ) {m n : ℤ} (h : m ≤ n) :
    imageSubobject (logWeightSheafInclusion D p m) ≤ imageSubobject (logWeightSheafInclusion D p n) := by
  rw [← sheafMap_inclusion D p h]
  exact imageSubobject_comp_le _ _

private theorem subcomplex_mono (D : SimpleNormalCrossingDivisor X) : Monotone (logWeightSubcomplex D) := by
  intro m n h
  apply SubcomplexOfDegreeSubobjects.le_of_component_le
  intro i
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with p hp
    subst i
    let e := logarithmicTermIso D p
    have hm : (Subobject.map e.hom).obj (imageSubobject ((logWeightSubcomplex D m).arrow.f p)) =
        imageSubobject (logWeightSheafInclusion D p m) := by
      rw [← CochainImageSubcomplex.image_postcomp]
      exact Classical.choose_spec (exists_logWeightSubcomplex D m) p
    have hn : (Subobject.map e.hom).obj (imageSubobject ((logWeightSubcomplex D n).arrow.f p)) =
        imageSubobject (logWeightSheafInclusion D p n) := by
      rw [← CochainImageSubcomplex.image_postcomp]
      exact Classical.choose_spec (exists_logWeightSubcomplex D n) p
    apply (Subobject.mapIsoToOrderIso e).le_iff_le.mp
    simp only [Subobject.mapIsoToOrderIso_apply]
    rw [hm,hn]
    exact term_images_mono D p h
  · have hz : IsZero ((logarithmicDeRham D).X i) := by
      haveI : (logarithmicDeRham D).IsStrictlyGE 0 :=
        inferInstanceAs (CochainComplex.IsStrictlyGE
          ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)
      exact (logarithmicDeRham D).isZero_of_isStrictlyGE 0 i (by omega)
    letI := Subobject.subsingleton_of_isZero hz
    exact le_of_eq (Subsingleton.elim _ _)

end CodexLogWeightOrderProof

namespace CodexLogWeightLowerProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
variable {X : AnalyticManifold}

private theorem component_zero {A : Type*} [Category A] [Abelian A]
    {K C : CochainComplex A ℤ} (u : K ⟶ C) [Mono u] (i : ℤ) {B : A} (e : C.X i ≅ B)
    (h : imageSubobject (u.f i ≫ e.hom) = ⊥) : IsZero (K.X i) := by
  have he : imageSubobject (u.f i) = ⊥ := by
    apply (Subobject.mapIsoToOrderIso e).injective
    simp only [Subobject.mapIsoToOrderIso_apply]
    rw [← CochainImageSubcomplex.image_postcomp,h,Subobject.map_bot]
  haveI : Mono (u.f i) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval A (ComplexShape.up ℤ) i).map u))
  exact SubcomplexOfDegreeSubobjects.isZero_of_image_bot _ he

private theorem component_zero_of_target {A : Type*} [Category A] [Abelian A]
    {K C : CochainComplex A ℤ} (u : K ⟶ C) [Mono u] (i : ℤ) (h : IsZero (C.X i)) : IsZero (K.X i) := by
  haveI : Mono (u.f i) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval A (ComplexShape.up ℤ) i).map u))
  exact IsZero.of_mono (u.f i) h

private theorem component_zero_image {A : Type*} [Category A] [Abelian A]
    {K C : CochainComplex A ℤ} (u : K ⟶ C) [Mono u] (i : ℤ) {B : A} (e : C.X i ≅ B) (Z : A)
    (h : imageSubobject (u.f i ≫ e.hom) = imageSubobject (0 : Z ⟶ B)) : IsZero (K.X i) := by
  exact component_zero u i e (h.trans imageSubobject_zero)

private theorem inclusion_zero (D : SimpleNormalCrossingDivisor X) (p : ℕ) (m : ℤ) (hm : m < 0) :
    logWeightSheafInclusion D p m = 0 := by
  letI : HasZeroMorphisms (TopCat.Presheaf (ModuleCat ℂ) X.space) :=
    inferInstanceAs (HasZeroMorphisms ((Opens X.space)ᵒᵖ ⥤ ModuleCat ℂ))
  let α : logWeightPresheaf D p m ⟶ logFormPresheaf D p :=
    { app := fun V => ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        rfl }
  have hα : α = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a.val = 0
    have ha : LogWeightMembership D V.unop p m a.val := a.property
    rwa [LogWeightMembership,if_pos hm] at ha
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  change F.map α = 0
  rw [hα]
  exact F.map_zero _ _

private theorem negative_complex_of_spec (D : SimpleNormalCrossingDivisor X) (m : ℤ) (hm : m < 0)
    (S : Subobject (logarithmicDeRham D))
    (hS : ∀ p : ℕ, imageSubobject (S.arrow.f p ≫ (logarithmicTermIso D p).hom) =
      imageSubobject (logWeightSheafInclusion D p m)) (i : ℤ) :
    IsZero ((S : CochainComplex (ModuleSheaf ℂ X.space) ℤ).X i) := by
  letI : HasZeroMorphisms (TopCat.Sheaf (ModuleCat.{0} ℂ) X.space) :=
    inferInstanceAs (HasZeroMorphisms (ModuleSheaf ℂ X.space))
  letI : HasZeroObject (TopCat.Sheaf (ModuleCat.{0} ℂ) X.space) :=
    inferInstanceAs (HasZeroObject (ModuleSheaf ℂ X.space))
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with p hp
    subst i
    let e := logarithmicTermIso D p
    have hz : imageSubobject (logWeightSheafInclusion D p m) =
        imageSubobject (0 : logWeightSheaf D p m ⟶ logarithmicFormSheaf D p) :=
      congrArg (fun f : logWeightSheaf D p m ⟶ logarithmicFormSheaf D p => imageSubobject f)
        (inclusion_zero D p m hm)
    exact component_zero_image S.arrow p e (logWeightSheaf D p m) ((hS p).trans hz)
  · have hz : IsZero ((logarithmicDeRham D).X i) := by
      haveI : (logarithmicDeRham D).IsStrictlyGE 0 :=
        inferInstanceAs (CochainComplex.IsStrictlyGE
          ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)
      exact (logarithmicDeRham D).isZero_of_isStrictlyGE 0 i (by omega)
    exact component_zero_of_target S.arrow i hz

private theorem negative_complex (D : SimpleNormalCrossingDivisor X) (m : ℤ) (hm : m < 0) (i : ℤ) :
    IsZero ((logWeightSubcomplex D m : CochainComplex (ModuleSheaf ℂ X.space) ℤ).X i) := by
  exact negative_complex_of_spec D m hm (logWeightSubcomplex D m)
    (Classical.choose_spec (exists_logWeightSubcomplex D m)) i

private theorem degree_lower (D : SimpleNormalCrossingDivisor X) (i : ℤ) :
    ∃ m : ℤ, IsZero ((logWeightSubcomplex D m : CochainComplex (ModuleSheaf ℂ X.space) ℤ).X i) :=
  ⟨-1,negative_complex D (-1) (by omega) i⟩

end CodexLogWeightLowerProof

end CodexLogWeightOrderProofs

section CodexLogWeightUpperCompletion
open scoped Topology
open Filter ContinuousAlternatingMap

namespace CodexSimplePoleFixedChart63
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold}

private theorem equation_ne_iff (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (z : Coordinates X) (hz : z ∈ c.chart.val.target) :
    localEquation c z ≠ 0 ↔ c.chart.val.symm z ∈ D.openComplement := by
  classical
  constructor
  · intro hn hD
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hD
    obtain ⟨j,hj,hzj⟩ :=
      (c.component_equation i _ (c.chart.val.map_target hz)).1 hi
    have hjn := Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ j)
    apply hjn
    simpa only [c.chart.val.right_inv hz] using hzj
  · intro hc
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj hzero
    have hD : c.chart.val.symm z ∈ D.component (c.label j) :=
      (c.component_equation (c.label j) _ (c.chart.val.map_target hz)).2
        ⟨j,rfl,by simpa only [c.chart.val.right_inv hz] using hzero⟩
    exact hc (Set.mem_iUnion.mpr ⟨c.label j,hD⟩)

private theorem nonzero_domain (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
      z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart := by
  have hz0 : c.chart.val x ∈ chartDomain X V c.chart := by
    refine ⟨c.chart.val.map_source c.contains,?_⟩
    change c.chart.val.symm (c.chart.val x) ∈ interior (V : Set X.space)
    rw [c.chart.val.left_inv c.contains,V.isOpen.interior_eq]
    exact hx
  filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz0]
    with z hz hn
  refine ⟨hz.1,?_⟩
  rw [interior_inter,D.openComplement.isOpen.interior_eq]
  exact ⟨hz.2,(equation_ne_iff D c z hz.1).1 hn⟩

private theorem analytic_off (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) p)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 → AnalyticAt ℂ (a.val c.chart) z := by
  filter_upwards [nonzero_domain D V x hx c] with z hz hn
  exact a.property.2 c.chart z (hz hn)

private theorem extension (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) p)
    (ha : HasSimplePole D V p a) (x : X.space) (hx : x ∈ V)
    (c : AdaptedChart D.component x) :
    ∃ B : Coordinates X → Alt X p, AnalyticAt ℂ B (c.chart.val x) ∧
      ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
        B z = localEquation c z • a.val c.chart z := by
  classical
  obtain ⟨d,b,hb⟩ := ha x hx
  obtain ⟨q,hq,hqn,hqe⟩ := ChartEquationRatio.exists_ratio c.chart d.chart
    (fun j => Fin.castLE c.branches_le j) (fun j => Fin.castLE d.branches_le j)
    c.label d.label D.component x c.contains d.contains
    (fun j y hy => c.component_equation j y hy)
    (fun j y hy => d.component_equation j y hy)
  have hz0 : c.chart.val x ∈ chartDomain X ((V : Set X.space) ∩ d.chart.val.source) c.chart := by
    refine ⟨c.chart.val.map_source c.contains,?_⟩
    change c.chart.val.symm (c.chart.val x) ∈ interior _
    rw [c.chart.val.left_inv c.contains,interior_inter,V.isOpen.interior_eq,
      d.chart.val.open_source.interior_eq]
    exact ⟨hx,d.contains⟩
  refine ⟨fun z => q z • b.val c.chart z,hq.smul (b.property.2 c.chart _ hz0),?_⟩
  filter_upwards [hqe,
    (c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz0,
    nonzero_domain D V x hx c] with z hqz hzB hzA hn
  let y := c.chart.val.symm z
  have hyC : y ∈ c.chart.val.source := c.chart.val.map_target hzB.1
  have hyD : y ∈ d.chart.val.source := (interior_subset hzB.2).2
  have hyB : y ∈ interior ((V : Set X.space) ∩ d.chart.val.source) := hzB.2
  have hyA : y ∈ interior ((V : Set X.space) ∩ D.openComplement) := (hzA hn).2
  have hzd : d.chart.val y ∈
      chartDomain X ((V : Set X.space) ∩ d.chart.val.source ∩ D.openComplement) d.chart := by
    refine ⟨d.chart.val.map_source hyD,?_⟩
    change d.chart.val.symm (d.chart.val y) ∈ interior _
    rw [d.chart.val.left_inv hyD,interior_inter,D.openComplement.isOpen.interior_eq]
    exact ⟨hyB,(interior_subset hyA).2⟩
  have he := HolomorphicLocalScalarProduct.scalar_eq_in_chart b a d.chart c.chart y
    hyB hyA hyD hyC (localEquation d (d.chart.val y)) (hb _ hzd)
  have hcz : c.chart.val y = z := c.chart.val.right_inv hzB.1
  rw [hcz] at he
  have hratio : localEquation c z = q z * localEquation d (d.chart.val y) := hqz
  rw [he,smul_smul,← hratio]

end CodexSimplePoleFixedChart63

namespace CodexStacksLogLocalGen63
open MixedHodge.PetersSteenbrink.Ch04 CoordinatePoleIdentity
attribute [local instance] Classical.propDecidable

private def branches {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) : Finset (Fin X.dimension) :=
  Finset.univ.image (fun j : Fin c.branches => Fin.castLE c.branches_le j)

private theorem product_branches {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (z : Coordinates X) :
    product (branches c) z = localEquation c z := by
  unfold product branches localEquation
  rw [Finset.prod_image]
  intro a _ b _ hab
  apply Fin.ext
  exact congrArg (fun j : Fin X.dimension => j.val) hab

/-- For an original Chapter IV logarithmic form (both simple-pole conditions),
the holomorphic pole extension has coefficients divisible by the omitted branches.
No local-generation or coefficient-divisibility hypothesis is added. -/
private theorem coefficient_divisibility {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : TopologicalSpace.Opens X.space) (p : ℕ) (a : LogarithmicForm D V p)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ B : Coordinates X → Alt X p, AnalyticAt ℂ B (c.chart.val x) ∧
      (∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
        B z = localEquation c z • a.val.val c.chart z) ∧
      ∀ J : Fin p → Fin X.dimension,
        ∃ g : Coordinates X → ℂ, AnalyticAt ℂ g (c.chart.val x) ∧
          ∀ᶠ z in 𝓝 (c.chart.val x), B z (fun j => Pi.single (J j) 1) =
            (∏ i ∈ (branches c).filter (fun i => i ∉ Set.range J), z i) * g z := by
  obtain ⟨B,hB,hBA⟩ := CodexSimplePoleFixedChart63.extension D V p a.val a.property.1 x hx c
  obtain ⟨C,hC,hCA⟩ := CodexSimplePoleFixedChart63.extension D V (p+1)
    (formDerivative X ((V : Set X.space) ∩ D.openComplement) p a.val) a.property.2 x hx c
  have hA := CodexSimplePoleFixedChart63.analytic_off D V p a.val x hx c
  have hCA' : ∀ᶠ z in 𝓝 (c.chart.val x), product (branches c) z ≠ 0 →
      C z = product (branches c) z • extDeriv (a.val.val c.chart) z := by
    filter_upwards [hCA,CodexSimplePoleFixedChart63.nonzero_domain D V x hx c]
      with z hCz hDz hn
    have hn' : localEquation c z ≠ 0 := by simpa only [product_branches] using hn
    rw [hCz hn',product_branches]
    congr 1
    change (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart
      then extDeriv (a.val.val c.chart) z else 0) = _
    rw [if_pos (hDz hn')]
  have hA' : ∀ᶠ z in 𝓝 (c.chart.val x), product (branches c) z ≠ 0 →
      AnalyticAt ℂ (a.val.val c.chart) z := by
    simpa only [product_branches] using hA
  have hBA' : ∀ᶠ z in 𝓝 (c.chart.val x), product (branches c) z ≠ 0 →
      B z = product (branches c) z • a.val.val c.chart z := by
    simpa only [product_branches] using hBA
  have hId := CoordinatePoleIdentity.identity (branches c) (c.chart.val x)
    (a.val.val c.chart) B C hB hC hA' hBA' hCA'
  refine ⟨B,hB,hBA,?_⟩
  intro J
  exact StacksLogCoefficientDivision.coefficient_division (branches c) (c.chart.val x)
    B C hB hId J

end CodexStacksLogLocalGen63

namespace CodexLogBasisExpression63
open MixedHodge.PetersSteenbrink.Ch04 ContinuousAlternatingMap
attribute [local instance] Classical.propDecidable
variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    {c : AdaptedChart D x} {V : Set X.space}

private def regularRight (b : HolomorphicForm X V 1) :
    ∀ {p m}, LocalLogExpression c V p m → LocalLogExpression c V (p+1) m
  | _,_,.ordinary p a => .ordinary (p+1) (HolomorphicChartOperations.wedge a b)
  | _,_,.add a a' => .add (regularRight b a) (regularRight b a')
  | _,_,.scale r a => .scale r (regularRight b a)
  | _,_,.logFactor i a => .scale (-1) (.logFactor i (regularRight b a))
  | _,_,.increase a => .increase (regularRight b a)

private theorem regularRight_evaluate (b : HolomorphicForm X V 1) {p m}
    (a : LocalLogExpression c V p m) (z : Coordinates X) :
    (regularRight b a).evaluate z = localWedge X (a.evaluate z) (b.val c.chart z) := by
  induction a with
  | ordinary p a => rfl
  | add a a' ha ha' =>
    change (regularRight b a).evaluate z + (regularRight b a').evaluate z = _
    rw [ha,ha']
    simp only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq]
    exact (ComplexAlternatingWedge.wedge_add_left _ _ _).symm
  | scale r a ha =>
    change r • (regularRight b a).evaluate z = _
    rw [ha]
    simp only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq]
    exact (ComplexAlternatingWedge.wedge_smul_left r _ _).symm
  | logFactor i a ha =>
    change (-1 : ℂ) • localWedge X ((regularRight b a).evaluate z) _ = _
    rw [ha]
    ext v
    have hs := congrArg (fun t => t v)
      (HolomorphicChartOperations.wedge_right_swap (a.evaluate z)
        (dlogCoordinate X (Fin.castLE c.branches_le i) z) (b.val c.chart z))
    change (-1 : ℂ) *
      localWedge X (localWedge X (a.evaluate z) (b.val c.chart z))
        (dlogCoordinate X (Fin.castLE c.branches_le i) z) v = _
    change localWedge X (localWedge X (a.evaluate z)
      (dlogCoordinate X (Fin.castLE c.branches_le i) z)) (b.val c.chart z) v = - _ at hs
    exact (neg_one_mul _).trans hs.symm
  | increase a ha => exact ha


private def coordinateOne (c : AdaptedChart D x) (hV : V ⊆ c.chart.val.source)
    (i : Fin X.dimension) : HolomorphicForm X V 1 :=
  formDerivative X V 0 (HolomorphicChartOperations.scalar c.chart hV (fun z => z i)
    (fun y _ => (ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).analyticAt (c.chart.val y)))

private theorem coordinateOne_formula (c : AdaptedChart D x) (hV : V ⊆ c.chart.val.source)
    (i : Fin X.dimension) (z : Coordinates X) (hz : z ∈ chartDomain X V c.chart) :
    (coordinateOne c hV i).val c.chart z =
      RightWedgeAlternatize.one (ContinuousLinearMap.proj i) := by
  rw [coordinateOne,HolomorphicChartOperations.derivative_formula _ _ _ _ z hz]
  congr 1
  exact (ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).fderiv

private def scale (c : AdaptedChart D x) (z : Coordinates X) (i : Fin X.dimension) : ℂ :=
  if i.val < c.branches then (z i)⁻¹ else 1

private def expression (c : AdaptedChart D x) (hV : V ⊆ c.chart.val.source)
    (f : HolomorphicForm X V 0) : (p : ℕ) → (Fin p → Fin X.dimension) → LocalLogExpression c V p p
  | 0, _ => .ordinary 0 f
  | p+1, J =>
    if hi : (J (Fin.last p)).val < c.branches then
      .logFactor ⟨(J (Fin.last p)).val,hi⟩ (expression c hV f p (Fin.init J))
    else
      .increase (regularRight (coordinateOne c hV (J (Fin.last p)))
        (expression c hV f p (Fin.init J)))

private theorem expression_evaluate (c : AdaptedChart D x) (hV : V ⊆ c.chart.val.source)
    (f : HolomorphicForm X V 0) (p : ℕ) (J : Fin p → Fin X.dimension)
    (z : Coordinates X) (hz : z ∈ chartDomain X V c.chart) :
    (expression c hV f p J).evaluate z =
      f.val c.chart z (fun i : Fin 0 => Fin.elim0 i) •
        CoordinateDeterminantWedge.weighted (scale c z) J := by
  induction p with
  | zero =>
    rw [CoordinateDeterminantWedge.weighted_zero]
    ext v
    change f.val c.chart z v = _
    have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    rw [hv]
    simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,
      ContinuousAlternatingMap.constOfIsEmpty_apply,mul_one]
  | succ p ih =>
    have hw := CoordinateDeterminantWedge.weighted_snoc (scale c z) (Fin.init J) (J (Fin.last p))
    rw [Fin.snoc_init_self] at hw
    by_cases hi : (J (Fin.last p)).val < c.branches
    · rw [expression,dif_pos hi]
      change localWedge X ((expression c hV f p (Fin.init J)).evaluate z) _ = _
      rw [ih,HolomorphicChartOperations.wedge_eq,ComplexAlternatingWedge.wedge_smul_left]
      congr 1
      have hj : Fin.castLE c.branches_le ⟨(J (Fin.last p)).val,hi⟩ = J (Fin.last p) := Fin.ext rfl
      rw [hj]
      have hd : dlogCoordinate X (J (Fin.last p)) z =
          scale c z (J (Fin.last p)) • RightWedgeAlternatize.one (ContinuousLinearMap.proj (J (Fin.last p))) := by
        ext v
        simp only [dlogCoordinate,scale,if_pos hi,ContinuousAlternatingMap.smul_apply,
          RightWedgeAlternatize.one_apply,smul_eq_mul]
        rfl
      rw [hd,hw]
    · rw [expression,dif_neg hi]
      change (regularRight (coordinateOne c hV (J (Fin.last p)))
        (expression c hV f p (Fin.init J))).evaluate z = _
      rw [regularRight_evaluate,ih,coordinateOne_formula c hV _ z hz,
        HolomorphicChartOperations.wedge_eq,ComplexAlternatingWedge.wedge_smul_left]
      congr 1
      simpa only [scale,if_neg hi,one_smul] using hw

private def zeroExpression (c : AdaptedChart D x) (V : Set X.space) (p : ℕ) :
    (m : ℕ) → LocalLogExpression c V p m
  | 0 => .ordinary p 0
  | m+1 => .increase (zeroExpression c V p m)

private theorem zeroExpression_evaluate (c : AdaptedChart D x) (V : Set X.space) (p m : ℕ)
    (z : Coordinates X) : (zeroExpression c V p m).evaluate z = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private theorem finite_sum {ι : Type} (s : Finset ι) {p m : ℕ}
    (f : ι → LocalLogExpression c V p m) :
    ∃ e : LocalLogExpression c V p m, ∀ z, e.evaluate z = ∑ i ∈ s, (f i).evaluate z := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨zeroExpression c V p m,fun z => (zeroExpression_evaluate c V p m z).trans Finset.sum_empty.symm⟩
  | @insert i s hi ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨.add (f i) e,?_⟩
    intro z
    change (f i).evaluate z + e.evaluate z = _
    rw [he,Finset.sum_insert hi]

end CodexLogBasisExpression63

namespace CodexLogOpenGeneration63
open MixedHodge.PetersSteenbrink.Ch04 CodexStacksLogLocalGen63 AlternatingCoordinateExpansion
attribute [local instance] Classical.propDecidable

private theorem branches_mem {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (i : Fin X.dimension) :
    i ∈ branches c ↔ i.val < c.branches := by
  simp only [branches,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩

private theorem weighted_value {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (p : ℕ) (J : SortedIndex X.dimension p)
    (z : Coordinates X) (v : Fin p → Coordinates X) :
    CoordinateDeterminantWedge.weighted (CodexLogBasisExpression63.scale c z) J.val v =
      LogCoordinateBasis.value (branches c) z J v := by
  rw [CoordinateDeterminantWedge.weighted_apply]
  unfold LogCoordinateBasis.value
  congr 1
  funext i j
  simp only [CodexLogBasisExpression63.scale,LogCoordinateBasis.scale,branches_mem]

private theorem local_expansion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : LogarithmicForm D V p) (x : X.space) (hx : x ∈ V)
    (c : AdaptedChart D.component x) :
    ∃ O : Opens X.space, ∃ _hO : O ≤ V,
      x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ coeff : SortedIndex X.dimension p → HolomorphicForm X O 0,
        ∀ z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart,
          a.val.val c.chart z =
            ∑ J, (coeff J).val c.chart z (fun i : Fin 0 => Fin.elim0 i) •
              CoordinateDeterminantWedge.weighted (CodexLogBasisExpression63.scale c z) J.val := by
  obtain ⟨B,hB,hBA,hdiv⟩ := coefficient_divisibility D V p a x hx c
  choose f hf he using (fun J : SortedIndex X.dimension p => hdiv J.val)
  have hAll : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ J : SortedIndex X.dimension p,
      B z (fun j => Pi.single (J.val j) 1) =
        (∏ i ∈ (branches c).filter (fun i => i ∉ Set.range J.val), z i) * f J z :=
    Filter.eventually_all.mpr he
  obtain ⟨O,hO,hxO,hOS,hP,coeff,hcoeff⟩ := HolomorphicFiniteCoefficients.realize
    V x hx c.chart c.contains f hf _ (hBA.and hAll)
  refine ⟨O,hO,hxO,hOS,coeff,?_⟩
  intro z hz
  have hzO : z ∈ chartDomain X O c.chart :=
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hn : localEquation c z ≠ 0 :=
    (CodexSimplePoleFixedChart63.equation_ne_iff D c z hz.1).mpr (interior_subset hz.2).2
  have hBz : B z = CoordinatePoleIdentity.product (branches c) z • a.val.val c.chart z := by
    simpa only [product_branches] using (hP z hzO).1 hn
  have hcoef : ∀ J : SortedIndex X.dimension p,
      B z (fun j => Pi.single (J.val j) 1) =
        CoordinatePoleIdentity.product (LogCoordinateBasis.omitted (branches c) J) z * f J z :=
    (hP z hzO).2
  ext v
  have hv := LogCoordinateBasis.expansion (branches c) z (by rwa [product_branches])
    (a.val.val c.chart z) (B z) (fun J => f J z) hBz hcoef v
  simpa only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,weighted_value,hcoeff _ _ hzO] using hv

private theorem membership {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Opens X.space) (p : ℕ)
    (a : LogarithmicForm D V p) : LogWeightMembership D V p p a := by
  rw [LogWeightMembership,if_neg (by omega : ¬(p : ℤ)<0),Int.toNat_natCast]
  intro x hx
  let c := Classical.choice (D.adapted x)
  obtain ⟨O,hO,hxO,hOS,coeff,hexp⟩ := local_expansion D V p a x hx c
  refine ⟨c,O,hxO,hOS,?_⟩
  have hVO : (V : Set X.space) ∩ (O : Set X.space) = (O : Set X.space) :=
    Set.inter_eq_right.mpr hO
  rw [hVO]
  obtain ⟨e,he⟩ := CodexLogBasisExpression63.finite_sum
    (Finset.univ : Finset (SortedIndex X.dimension p))
    (fun J => CodexLogBasisExpression63.expression c hOS (coeff J) p J.val)
  refine ⟨e,?_⟩
  intro z hz
  rw [he,hexp z hz]
  apply Finset.sum_congr rfl
  intro J hJ
  exact (CodexLogBasisExpression63.expression_evaluate c hOS (coeff J) p J.val z
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩).symm

end CodexLogOpenGeneration63

namespace CodexLogWeightUpper63
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
variable {X : AnalyticManifold}

private theorem inclusion_iso (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    IsIso (logWeightSheafInclusion D p p) := by
  let α : logWeightPresheaf D p p ⟶ logFormPresheaf D p :=
    { app := fun V => ModuleCat.ofHom (logWeightSubmodule D V.unop p p).subtype
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        rfl }
  haveI : ∀ V, IsIso (α.app V) := by
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨?_,?_⟩
    · intro a b h
      exact Subtype.ext h
    · intro a
      exact ⟨⟨a,CodexLogOpenGeneration63.membership D V.unop p a⟩,rfl⟩
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  change IsIso (F.map α)
  infer_instance

private theorem component_full {A : Type*} [Category A] [Abelian A]
    {K C : CochainComplex A ℤ} (u : K ⟶ C) [Mono u] (i : ℤ) {B : A} (e : C.X i ≅ B)
    (h : imageSubobject (u.f i ≫ e.hom) = ⊤) : IsIso (u.f i) := by
  haveI : Mono (u.f i) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval A (ComplexShape.up ℤ) i).map u))
  haveI : IsIso (u.f i ≫ e.hom) := SubcomplexOfDegreeSubobjects.isIso_of_image_top _ h
  exact IsIso.of_isIso_comp_right (u.f i) e.hom

private theorem degree_upper (D : SimpleNormalCrossingDivisor X) (i : ℤ) :
    ∃ m : ℤ, IsIso ((logWeightSubcomplex D m).arrow.f i) := by
  letI : HasZeroMorphisms (TopCat.Sheaf (ModuleCat.{0} ℂ) X.space) :=
    inferInstanceAs (HasZeroMorphisms (ModuleSheaf ℂ X.space))
  letI : HasZeroObject (TopCat.Sheaf (ModuleCat.{0} ℂ) X.space) :=
    inferInstanceAs (HasZeroObject (ModuleSheaf ℂ X.space))
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with p hp
    subst i
    refine ⟨p,?_⟩
    haveI : IsIso (logWeightSheafInclusion D p p) := inclusion_iso D p
    apply component_full (logWeightSubcomplex D p).arrow p (logarithmicTermIso D p)
    refine (Classical.choose_spec (exists_logWeightSubcomplex D p) p).trans ?_
    rw [imageSubobject_mono,Subobject.mk_eq_top_of_isIso]
  · refine ⟨0,?_⟩
    have hz : IsZero ((logarithmicDeRham D).X i) := by
      haveI : (logarithmicDeRham D).IsStrictlyGE 0 :=
        inferInstanceAs (CochainComplex.IsStrictlyGE
          ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)
      exact (logarithmicDeRham D).isZero_of_isStrictlyGE 0 i (by omega)
    haveI : Mono ((logWeightSubcomplex D 0).arrow.f i) :=
      inferInstanceAs (Mono ((HomologicalComplex.eval (ModuleSheaf ℂ X.space)
        (ComplexShape.up ℤ) i).map (logWeightSubcomplex D 0).arrow))
    have hs := IsZero.of_mono ((logWeightSubcomplex D 0).arrow.f i) hz
    exact isIso_of_source_target_iso_zero _ hs.isoZero hz.isoZero

end CodexLogWeightUpper63

end CodexLogWeightUpperCompletion

def logWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Increasing ℂ X.space (logarithmicDeRham D) where
  step := logWeightSubcomplex D
  monotone := by exact CodexLogWeightOrderProof.subcomplex_mono D
  degree_lower := by exact CodexLogWeightLowerProof.degree_lower D
  degree_upper := by exact CodexLogWeightUpper63.degree_upper D

def logHodge {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Decreasing ℂ X.space (logarithmicDeRham D) where
  step := stupidSubcomplex (logarithmicDeRham D)
  antitone := by
    intro p q hpq
    exact CodexAIGC.SubcomplexOfDegreeSubobjects.stupid_antitone p q hpq
      (stupidSubcomplex (logarithmicDeRham D) p) (stupidSubcomplex (logarithmicDeRham D) q)
      (Classical.choose_spec (exists_stupidSubcomplex (logarithmicDeRham D) p))
      (Classical.choose_spec (exists_stupidSubcomplex (logarithmicDeRham D) q))
  degree_lower := by
    intro n
    exact ⟨n, (Classical.choose_spec
      (exists_stupidSubcomplex (logarithmicDeRham D) n) n).1 le_rfl⟩
  degree_upper := by
    intro n
    exact ⟨n+1, (Classical.choose_spec
      (exists_stupidSubcomplex (logarithmicDeRham D) (n+1)) n).2 (by omega)⟩

def logBifiltered {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    BoundedBifiltered ℂ X.space where
  complex := logarithmicDeRham D
  boundedBelow := logarithmicDeRham_bounded D
  weight := logWeight D
  hodge := logHodge D

/-- The canonical filtration has full terms below m, ker(d) in degree m,
and zero terms above m. It is different from the stupid filtration. -/
theorem exists_canonicalSubcomplex {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex (ModuleSheaf R T) ℤ) (m : ℤ) :
    ∃ S : Subobject C, ∀ n : ℤ,
      (n < m → IsIso (S.arrow.f n)) ∧
      (n = m → degreeImage S n = kernelSubobject (C.d n (n+1))) ∧
      (m < n → IsZero ((S : CochainComplex (ModuleSheaf R T) ℤ).X n)) := by
  exact CodexAIGC.SubcomplexOfDegreeSubobjects.exists_canonical_subcomplex C m

def canonicalSubcomplex {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex (ModuleSheaf R T) ℤ) (m : ℤ) : Subobject C :=
  Classical.choose (exists_canonicalSubcomplex C m)

/-- For bounded-below complexes any subcomplex is again bounded below. -/
def subcomplexPlus {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf R T)) (S : Subobject C.obj) :
    CochainComplex.Plus (ModuleSheaf R T) := ⟨S, by
      obtain ⟨n, hn⟩ := C.property
      letI := hn
      refine ⟨n, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
      intro i hi
      exact IsZero.of_mono (S.arrow.f i) (C.obj.isZero_of_isStrictlyGE n i hi)⟩

def hypercohomologyImage {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf R T)) (S : Subobject C.obj) (k : ℤ) :
    Submodule R (hypercohomology R T C k) :=
  LinearMap.range ((hypercohomologyComparisonFunctor T R k).map
    (ObjectProperty.homMk S.arrow : subcomplexPlus C S ⟶ C)).hom

def logCohomologyWeight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (k m : ℤ) : Submodule ℂ (hypercohomology ℂ X.space (logarithmicPlus D) k) :=
  hypercohomologyImage (logarithmicPlus D) ((logWeight D).step (m-k)) k

def logCohomologyHodge {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (k p : ℤ) : Submodule ℂ (hypercohomology ℂ X.space (logarithmicPlus D) k) :=
  hypercohomologyImage (logarithmicPlus D) ((logHodge D).step p) k

/-- On X, this is the direct image of the genuine holomorphic form sheaf on U:
before sheafification its sections on V are holomorphic forms on V intersect U. -/
def puncturedFormPresheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (HolomorphicForm X ((V.unop : Set X.space) ∩ D.openComplement) p)
  map f := ModuleCat.ofHom (formRestrict X
    (Set.inter_subset_inter_left _ (leOfHom f.unop)) p)
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
      then a.val e z else 0) = a.val e z
    by_cases hz : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
    · exact if_pos hz
    · exact (if_neg hz).trans (a.property.1.1 e z hz).symm
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X ((W.unop : Set X.space) ∩ D.openComplement) e
      then a.val e z else 0) =
      (if z ∈ chartDomain X ((W.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
          then a.val e z else 0) else 0)
    by_cases hz : z ∈ chartDomain X ((W.unop : Set X.space) ∩ D.openComplement) e
    · have hv : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e :=
        ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ (leOfHom g.unop)) hz.2⟩
      simp only [if_pos hz, if_pos hv]
    · simp only [if_neg hz]

def puncturedFormSheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) : ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (puncturedFormPresheaf D p)

def puncturedDifferential {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    puncturedFormSheaf D p ⟶ puncturedFormSheaf D (p+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    { app := fun V => ModuleCat.ofHom
        (formDerivative X ((V.unop : Set X.space) ∩ D.openComplement) p)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        exact formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p }

theorem puncturedDifferential_squared {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    puncturedDifferential D p ≫ puncturedDifferential D (p+1) = 0 := by
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let H (q : ℕ) : (Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ := puncturedFormPresheaf D q
  let δ (q : ℕ) : H q ⟶ H (q+1) :=
    { app := fun V => ModuleCat.ofHom
        (formDerivative X ((V.unop : Set X.space) ∩ D.openComplement) q)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        exact formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) q }
  change F.map (δ p) ≫ F.map (δ (p+1)) = 0
  rw [← F.map_comp]
  have h : δ p ≫ δ (p+1) = (0 : H p ⟶ H (p+1+1)) := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    exact formDerivative_squared X ((V.unop : Set X.space) ∩ D.openComplement) p
  rw [h]
  exact F.map_zero _ _

def puncturedDeRhamNat {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  CochainComplex.of (puncturedFormSheaf D) (puncturedDifferential D)
    (puncturedDifferential_squared D)

def logInclusionNat {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    logarithmicDeRhamNat D ⟶ puncturedDeRhamNat D :=
  CochainComplex.ofHom (fun p =>
    (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
      { app := fun V => ModuleCat.ofHom (logarithmicFormSubmodule D V.unop p).subtype
        naturality := by
          intro V W f
          apply ModuleCat.hom_ext
          rfl }) (by
      intro p
      simp only [logarithmicDeRhamNat, puncturedDeRhamNat, CochainComplex.of_d,
        logDifferential, puncturedDifferential]
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

def logInclusion {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    logarithmicDeRham D ⟶ extendNat (puncturedDeRhamNat D) :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf ℂ X.space)).map
    (logInclusionNat D)

/-- Proposition 4.3, first assertion, on actual cochain complexes of module sheaves. -/
theorem proposition_4_3_inclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (logInclusion D) := by sorry

/-- Rf_* of a constant sheaf is computed by an actual injective resolution
in the source sheaf category, with termwise genuine direct image. -/
def derivedDirectImageConstantNat (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :
    CochainComplex (ModuleSheaf R T) ℕ :=
  let I := nativeInjectiveResolution R S (constantSheaf R S)
  let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  CochainComplex.of (fun n => F.obj (I.cocomplex.X n))
    (fun n => F.map (I.cocomplex.d n (n+1))) (by
      intro n
      rw [← F.map_comp, I.cocomplex.d_comp_d, F.map_zero])

def derivedDirectImageConstant (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :
    CochainComplex (ModuleSheaf R T) ℤ := extendNat (derivedDirectImageConstantNat R f)

theorem derivedDirectImageConstant_bounded (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃ n : ℤ, (derivedDirectImageConstant R f).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((derivedDirectImageConstantNat R f).extend ComplexShape.embeddingUpNat) 0)⟩

def derivedDirectImageConstantPlus (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨derivedDirectImageConstant R f, derivedDirectImageConstant_bounded R f⟩

/-- Proposition 4.3, derived constant-sheaf comparison. -/
theorem proposition_4_3_derived {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty ((CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj
      (derivedDirectImageConstantPlus ℂ D.inclusion) ≅
        (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q.obj (logarithmicPlus D)) := by sorry

/-- The W_m formula in Theorem 4.2: negative weights vanish, and all p-forms
have weight at most p. The middle range is the local wedge-generator definition. -/
theorem logarithmic_weight_negative {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    (m : ℤ) (hm : m < 0) : logWeightSubmodule D V p m = ⊥ := by 
  exact CodexLogWeightOrderProof.negative D V p m hm

section CodexLogSetGenerationCompletion
open scoped Topology
open Filter ContinuousAlternatingMap

namespace CodexSimplePoleNeighborhood64
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold}

private theorem extension (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    (a : HolomorphicForm X (V ∩ D.openComplement) p) (ha : HasSimplePole D V p a)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ O : Opens X.space, x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ B : Coordinates X → Alt X p,
        AnalyticOnNhd ℂ B (chartDomain X (V ∩ (O : Set X.space)) c.chart) ∧
        ∀ z ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart,
          B z = localEquation c z • a.val c.chart z := by
  classical
  obtain ⟨d,b,hb⟩ := ha x hx
  obtain ⟨q,hq,hqn,hqe⟩ := ChartEquationRatio.exists_ratio c.chart d.chart
    (fun j => Fin.castLE c.branches_le j) (fun j => Fin.castLE d.branches_le j)
    c.label d.label D.component x c.contains d.contains
    (fun j y hy => c.component_equation j y hy)
    (fun j y hy => d.component_equation j y hy)
  obtain ⟨U,hUP,hU,hxU⟩ := mem_nhds_iff.mp (hq.eventually_analyticAt.and hqe)
  let O : Opens X.space :=
    ⟨(c.chart.val.source ∩ c.chart.val ⁻¹' U) ∩ d.chart.val.source,
      (c.chart.val.isOpen_inter_preimage hU).inter d.chart.val.open_source⟩
  have hOS : (O : Set X.space) ⊆ c.chart.val.source := fun y hy => hy.1.1
  have hOD : (O : Set X.space) ⊆ d.chart.val.source := fun y hy => hy.2
  have hOU (z : Coordinates X) (hz : z ∈ chartDomain X (V ∩ (O : Set X.space)) c.chart) : z ∈ U := by
    have hy : c.chart.val.symm z ∈ O := (interior_subset hz.2).2
    simpa only [Set.mem_preimage,c.chart.val.right_inv hz.1] using hy.1.2
  have hOB (z : Coordinates X) (hz : z ∈ chartDomain X (V ∩ (O : Set X.space)) c.chart) :
      z ∈ chartDomain X (V ∩ d.chart.val.source) c.chart :=
    ⟨hz.1,interior_mono (Set.inter_subset_inter_right V hOD) hz.2⟩
  refine ⟨O,⟨⟨c.contains,hxU⟩,d.contains⟩,hOS,(fun z => q z • b.val c.chart z),?_,?_⟩
  · intro z hz
    exact ((hUP (hOU z hz)).1).smul (b.property.2 c.chart z (hOB z hz))
  · intro z hz
    have hzO : z ∈ chartDomain X (V ∩ (O : Set X.space)) c.chart :=
      ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
    have hzB := hOB z hzO
    let y := c.chart.val.symm z
    have hyC : y ∈ c.chart.val.source := c.chart.val.map_target hz.1
    have hyD : y ∈ d.chart.val.source := (interior_subset hzB.2).2
    have hyB : y ∈ interior (V ∩ d.chart.val.source) := hzB.2
    have hyA : y ∈ interior (V ∩ D.openComplement) :=
      interior_mono (show ((V ∩ (O : Set X.space)) ∩ D.openComplement) ⊆ V ∩ D.openComplement
        from fun t ht => ⟨ht.1.1,ht.2⟩) hz.2
    have hzd : d.chart.val y ∈ chartDomain X (V ∩ d.chart.val.source ∩ D.openComplement) d.chart := by
      refine ⟨d.chart.val.map_source hyD,?_⟩
      change d.chart.val.symm (d.chart.val y) ∈ interior _
      rw [d.chart.val.left_inv hyD,interior_inter,D.openComplement.isOpen.interior_eq]
      exact ⟨hyB,(interior_subset hyA).2⟩
    have he := HolomorphicLocalScalarProduct.scalar_eq_in_chart b a d.chart c.chart y
      hyB hyA hyD hyC (localEquation d (d.chart.val y)) (hb _ hzd)
    have hcz : c.chart.val y = z := c.chart.val.right_inv hz.1
    rw [hcz] at he
    have hratio : localEquation c z = q z * localEquation d (d.chart.val y) := (hUP (hOU z hzO)).2
    change q z • b.val c.chart z = _
    rw [he,smul_smul,← hratio]

private theorem complement_domain (D : SimpleNormalCrossingDivisor X) {x : X.space}
    (c : AdaptedChart D.component x) (V : Set X.space) (z : Coordinates X)
    (hz : z ∈ chartDomain X V c.chart) (hn : localEquation c z ≠ 0) :
    z ∈ chartDomain X (V ∩ D.openComplement) c.chart := by
  refine ⟨hz.1,?_⟩
  rw [interior_inter,D.openComplement.isOpen.interior_eq]
  exact ⟨hz.2,(CodexSimplePoleFixedChart63.equation_ne_iff D c z hz.1).mp hn⟩

end CodexSimplePoleNeighborhood64

namespace CodexLogSetCoefficient64
open MixedHodge.PetersSteenbrink.Ch04 CodexStacksLogLocalGen63 CoordinatePoleIdentity

private theorem neighborhood {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p)
    (x : X.space) (hx : x ∈ V) (c : AdaptedChart D.component x) :
    ∃ O : Opens X.space, x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ B : Coordinates X → Alt X p,
        (∀ z ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart,
          B z = localEquation c z • a.val.val c.chart z) ∧
        ∀ J : Fin p → Fin X.dimension, ∃ g : Coordinates X → ℂ,
          AnalyticOnNhd ℂ g (chartDomain X (V ∩ (O : Set X.space)) c.chart) ∧
          ∀ z ∈ chartDomain X (V ∩ (O : Set X.space)) c.chart,
            B z (fun j => Pi.single (J j) 1) =
              product ((branches c).filter (fun i => i ∉ Set.range J)) z * g z := by
  classical
  obtain ⟨Oa,hxa,hOa,B,hB,hBA⟩ := CodexSimplePoleNeighborhood64.extension D V p
    a.val a.property.1 x hx c
  obtain ⟨Oc,hxc,hOc,C,hC,hCA⟩ := CodexSimplePoleNeighborhood64.extension D V (p+1)
    (formDerivative X (V ∩ D.openComplement) p a.val) a.property.2 x hx c
  let O := Oa ⊓ Oc
  let U := chartDomain X (V ∩ (O : Set X.space)) c.chart
  have hU : IsOpen U := c.chart.val.isOpen_inter_preimage_symm isOpen_interior
  have hUa : U ⊆ chartDomain X (V ∩ (Oa : Set X.space)) c.chart := by
    intro z hz
    exact ⟨hz.1,interior_mono (show V ∩ (O : Set X.space) ⊆ V ∩ (Oa : Set X.space)
      from fun y hy => ⟨hy.1,hy.2.1⟩) hz.2⟩
  have hUc : U ⊆ chartDomain X (V ∩ (Oc : Set X.space)) c.chart := by
    intro z hz
    exact ⟨hz.1,interior_mono (show V ∩ (O : Set X.space) ⊆ V ∩ (Oc : Set X.space)
      from fun y hy => ⟨hy.1,hy.2.2⟩) hz.2⟩
  have hBA' : ∀ z ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart,
      B z = localEquation c z • a.val.val c.chart z := by
    intro z hz
    exact hBA z ⟨hz.1,interior_mono (show (V ∩ (O : Set X.space)) ∩ D.openComplement ⊆
      (V ∩ (Oa : Set X.space)) ∩ D.openComplement from fun y hy => ⟨⟨hy.1.1,hy.1.2.1⟩,hy.2⟩) hz.2⟩
  have hCA' : ∀ z ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart,
      C z = localEquation c z • extDeriv (a.val.val c.chart) z := by
    intro z hz
    have he := hCA z ⟨hz.1,interior_mono (show (V ∩ (O : Set X.space)) ∩ D.openComplement ⊆
      (V ∩ (Oc : Set X.space)) ∩ D.openComplement from fun y hy => ⟨⟨hy.1.1,hy.1.2.2⟩,hy.2⟩) hz.2⟩
    have hzA : z ∈ chartDomain X (V ∩ D.openComplement) c.chart :=
      ⟨hz.1,interior_mono (show (V ∩ (O : Set X.space)) ∩ D.openComplement ⊆ V ∩ D.openComplement
        from fun y hy => ⟨hy.1.1,hy.2⟩) hz.2⟩
    rw [he]
    congr 1
    change (if z ∈ chartDomain X (V ∩ D.openComplement) c.chart
      then extDeriv (a.val.val c.chart) z else 0) = _
    exact if_pos hzA
  refine ⟨O,⟨hxa,hxc⟩,(fun y hy => hOa hy.1),B,hBA',?_⟩
  intro J
  apply AnalyticCoordinateQuotientGluing.glue _ U hU (fun z => B z (fun j => Pi.single (J j) 1))
  intro z hz
  have hDom : ∀ᶠ w in 𝓝 z, product (branches c) w ≠ 0 →
      w ∈ chartDomain X ((V ∩ (O : Set X.space)) ∩ D.openComplement) c.chart := by
    filter_upwards [hU.mem_nhds hz] with w hw hn
    exact CodexSimplePoleNeighborhood64.complement_domain D c _ w hw (by simpa only [product_branches] using hn)
  have hA : ∀ᶠ w in 𝓝 z, product (branches c) w ≠ 0 → AnalyticAt ℂ (a.val.val c.chart) w := by
    filter_upwards [hDom] with w hw hn
    have hD := hw hn
    exact a.val.property.2 c.chart w
      ⟨hD.1,interior_mono (show (V ∩ (O : Set X.space)) ∩ D.openComplement ⊆ V ∩ D.openComplement
        from fun y hy => ⟨hy.1.1,hy.2⟩) hD.2⟩
  have hBe : ∀ᶠ w in 𝓝 z, product (branches c) w ≠ 0 →
      B w = product (branches c) w • a.val.val c.chart w := by
    filter_upwards [hDom] with w hw hn
    simpa only [product_branches] using hBA' w (hw hn)
  have hCe : ∀ᶠ w in 𝓝 z, product (branches c) w ≠ 0 →
      C w = product (branches c) w • extDeriv (a.val.val c.chart) w := by
    filter_upwards [hDom] with w hw hn
    simpa only [product_branches] using hCA' w (hw hn)
  have hId := CoordinatePoleIdentity.identity (branches c) z (a.val.val c.chart) B C
    (hB z (hUa hz)) (hC z (hUc hz)) hA hBe hCe
  exact StacksLogCoefficientDivision.coefficient_division (branches c) z B C (hB z (hUa hz)) hId J

end CodexLogSetCoefficient64

namespace CodexLogSetGeneration64
open MixedHodge.PetersSteenbrink.Ch04 AlternatingCoordinateExpansion CodexStacksLogLocalGen63
attribute [local instance] Classical.propDecidable

private theorem membership {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p) : LogWeightMembership D V p p a := by
  rw [LogWeightMembership,if_neg (by omega : ¬(p : ℤ)<0),Int.toNat_natCast]
  intro x hx
  let c := Classical.choice (D.adapted x)
  obtain ⟨O,hxO,hOS,B,hBA,hdiv⟩ := CodexLogSetCoefficient64.neighborhood D V p a x hx c
  let W : Set X.space := V ∩ (O : Set X.space)
  have hWS : W ⊆ c.chart.val.source := fun y hy => hOS hy.2
  choose f hf he using (fun J : SortedIndex X.dimension p => hdiv J.val)
  have hq : ∀ J y, y ∈ interior W → AnalyticAt ℂ (f J) (c.chart.val y) := by
    intro J y hy
    have hyS := hWS (interior_subset hy)
    apply hf J (c.chart.val y)
    refine ⟨c.chart.val.map_source hyS,?_⟩
    simpa only [Set.mem_preimage,c.chart.val.left_inv hyS] using hy
  let coeff (J : SortedIndex X.dimension p) : HolomorphicForm X W 0 :=
    HolomorphicChartOperations.scalar c.chart hWS (f J) (hq J)
  have hcoeff (J : SortedIndex X.dimension p) (z : Coordinates X)
      (hz : z ∈ chartDomain X W c.chart) :
      (coeff J).val c.chart z (fun i : Fin 0 => Fin.elim0 i) = f J z := by
    dsimp only [coeff]
    rw [HolomorphicChartOperations.scalar_formula c.chart hWS (f J) (hq J) z hz]
    rfl
  obtain ⟨e,heval⟩ := CodexLogBasisExpression63.finite_sum
    (Finset.univ : Finset (SortedIndex X.dimension p))
    (fun J => CodexLogBasisExpression63.expression c hWS (coeff J) p J.val)
  refine ⟨c,O,hxO,hOS,e,?_⟩
  intro z hz
  have hzW : z ∈ chartDomain X W c.chart := ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hn : localEquation c z ≠ 0 :=
    (CodexSimplePoleFixedChart63.equation_ne_iff D c z hz.1).mpr (interior_subset hz.2).2
  have hBz : B z = CoordinatePoleIdentity.product (branches c) z • a.val.val c.chart z := by
    simpa only [product_branches] using hBA z hz
  have hcoef : ∀ J : SortedIndex X.dimension p,
      B z (fun j => Pi.single (J.val j) 1) =
        CoordinatePoleIdentity.product (LogCoordinateBasis.omitted (branches c) J) z * f J z :=
    fun J => he J z hzW
  rw [heval]
  have heach (J : SortedIndex X.dimension p) :
      (CodexLogBasisExpression63.expression c hWS (coeff J) p J.val).evaluate z =
        f J z • CoordinateDeterminantWedge.weighted (CodexLogBasisExpression63.scale c z) J.val := by
    rw [CodexLogBasisExpression63.expression_evaluate c hWS (coeff J) p J.val z hzW,hcoeff J z hzW]
  simp only [heach]
  ext v
  have hv := LogCoordinateBasis.expansion (branches c) z (by rwa [product_branches])
    (a.val.val c.chart z) (B z) (fun J => f J z) hBz hcoef v
  simpa only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,CodexLogOpenGeneration63.weighted_value] using hv

private def raise {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    {c : AdaptedChart D x} {V : Set X.space} {p m : ℕ} (a : LocalLogExpression c V p m) :
    (n : ℕ) → LocalLogExpression c V p (m+n)
  | 0 => a
  | n+1 => .increase (raise a n)

private theorem raise_evaluate {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    {c : AdaptedChart D x} {V : Set X.space} {p m : ℕ} (a : LocalLogExpression c V p m)
    (n : ℕ) (z : Coordinates X) : (raise a n).evaluate z = a.evaluate z := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem membership_at_weight {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (m : ℤ) (hm : (p : ℤ) ≤ m) (a : LogarithmicForm D V p) :
    LogWeightMembership D V p m a := by
  have ha := membership D V p a
  rw [LogWeightMembership,if_neg (by omega : ¬(p : ℤ)<0),Int.toNat_natCast] at ha
  rw [LogWeightMembership,if_neg (by omega : ¬m<0)]
  intro x hx
  obtain ⟨c,O,hxO,hOS,e,he⟩ := ha x hx
  have hnat : p ≤ m.toNat := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hnat
  have hex : ∃ f : LocalLogExpression c (V ∩ (O : Set X.space)) p m.toNat,
      ∀ z, f.evaluate z = e.evaluate z := by
    rw [hk]
    exact ⟨raise e k,raise_evaluate e k⟩
  obtain ⟨f,hf⟩ := hex
  exact ⟨c,O,hxO,hOS,f,fun z hz => (he z hz).trans (hf z).symm⟩

private theorem exhaustive {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (m : ℤ) (hm : (p : ℤ) ≤ m) :
    logWeightSubmodule D V p m = ⊤ := by
  apply top_unique
  intro a ha
  exact membership_at_weight D V p m hm a

end CodexLogSetGeneration64

end CodexLogSetGenerationCompletion

theorem logarithmic_weight_exhaustive {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    (m : ℤ) (hm : (p : ℤ) ≤ m) : logWeightSubmodule D V p m = ⊤ := by exact CodexLogSetGeneration64.exhaustive D V p m hm

/-- The unnumbered local basis formula: every local logarithmic p-form is
an ordinary holomorphic form wedged with logarithmic coordinate factors,
after possibly shrinking an adapted chart. -/
theorem logarithmic_local_generation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    (a : LogarithmicForm D V p) : LogWeightMembership D V p p a := by exact CodexLogSetGeneration64.membership D V p a

/-- A local right-residue is contraction of a holomorphic extension of z_i*omega
with the coordinate normal vector in the LAST slot. In IV.2 iterated residues
use logarithmic factors on the LEFT, and the corresponding Koszul sign is explicit. -/
def rightResidueValue (X : AnalyticManifold) (p : ℕ) (i : Fin X.dimension)
    (b : Alt X (p+1)) (v : Fin p → Coordinates X) : ℂ :=
  b (Fin.snoc v (Pi.single i 1))

/-- Finite-dimensionality of constant-sheaf cohomology of a finite-type smooth
C-variety. It is a prerequisite theorem, not an extra hypothesis on Theorem 4.2. -/
instance ordinaryCohomology_finite (U : SmoothVariety) (k : ℤ) :
    FiniteDimensional ℚ (ordinaryCohomology ℚ U.analytic.space k) := by sorry

/-- Theorem 4.2(1). The comparison identifies the genuine hypercohomology of
the logarithmic complex and constant-sheaf cohomology on its complement. -/
theorem theorem_4_2_1 {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    Nonempty (ordinaryCohomology ℂ U.analytic.space k ≃ₗ[ℂ]
      hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k) := by sorry

/-- Theorem 4.2(2), existence of a rational MHS with exactly the shifted W
and stupid F prescribed in the book. This record is an OUTPUT of the theorem;
none of its MHS conditions is assumed in GoodCompactification. The canonical
rational comparison itself is recorded and normalized in IV.3. -/
theorem theorem_4_2_2 {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ)
    :
    ∃ H : FieldMixedHodgeStructure ℚ (ordinaryCohomology ℚ U.analytic.space k),
      ∃ e : (ℂ ⊗[ℚ] ordinaryCohomology ℚ U.analytic.space k) ≃ₗ[ℂ]
        hypercohomology ℂ C.ambient.analytic.space (logarithmicPlus C.divisor.analytic) k,
        (∀ m, (LinearMap.range ((H.weight.step m).subtype.baseChange ℂ)).map e.toLinearMap =
            logCohomologyWeight C.divisor.analytic k m) ∧
        (∀ p, (H.hodge.step p).map e.toLinearMap = logCohomologyHodge C.divisor.analytic k p) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
