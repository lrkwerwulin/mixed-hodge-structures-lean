import CodexAIGCValuationLiftConvergence
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Topology
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.AffineAnalyticPoints CodexAIGC.ProductRingPointFamilies
open CodexAIGC.ComplexUltrafilter CodexAIGC.UltrafilterChartReindex
open CodexAIGC.ValuationLiftConvergence

namespace CodexAIGC.ValuativeAnalyticProper

private theorem exists_valuation_map_of_tendsto {I : Type} (u : Ultrafilter I)
    {Y : SmoothVariety} (d : AffineAnalyticChart Y.toBase Y.analytic Y.points)
    (y : I → d.domain) (y₀ : d.domain) (hy : Tendsto y (u : Filter I) (𝓝 y₀)) :
    ∃ Q : valuationSpec u ⟶ Y.scheme,
      Q ≫ Y.toBase = valuationBase u ∧
      genericInclusion u ≫ Q = germPoint u ≫ chartFamily d y := by
  let a := Pi.algHom ℂ (fun _ : I => ℂ) (fun i => d.evaluation (y i))
  let q := (Germ.coeRingHom (u : Filter I)).comp a.toRingHom
  have hq (r : chartRing d) : q r ∈ limitRing u := by
    apply germ_mem_limitRing
    have hr : Continuous (fun z : d.domain => d.evaluation z r) :=
      (continuous_apply r).comp d.euclideanTopology.continuous
    exact (hr.continuousAt.tendsto.comp hy)
  let b : chartRing d →+* limitRing u := q.codRestrict (limitRing u).toSubring hq
  let m := Spec.map (CommRingCat.ofHom b)
  refine ⟨m ≫ d.embedding, ?_, ?_⟩
  · rw [Category.assoc, d.over]
    change Spec.map (CommRingCat.ofHom b) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing d))) = Spec.map (CommRingCat.ofHom (constant u))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hb : b.comp (algebraMap ℂ (chartRing d)) = constant u := by
      apply RingHom.ext
      intro z
      apply Subtype.ext
      change (a (algebraMap ℂ (chartRing d) z) : GermField u) = Germ.const z
      apply Germ.coe_eq.mpr
      exact Filter.Eventually.of_forall (fun i => (d.evaluation (y i)).commutes z)
    rw [hb]
  · simp only [Category.assoc, chartFamily]
    have hb : genericInclusion u ≫ m = germPoint u ≫ Spec.map (CommRingCat.ofHom a.toRingHom) := by
      change Spec.map (CommRingCat.ofHom (algebraMap (limitRing u) (GermField u))) ≫
        Spec.map (CommRingCat.ofHom b) = Spec.map (CommRingCat.ofHom (Germ.coeRingHom (u : Filter I))) ≫
          Spec.map (CommRingCat.ofHom a.toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    simpa only [Category.assoc] using congrArg (fun t => t ≫ d.embedding) hb

/-- The analytic map of a proper algebraic morphism is proper for the
original topology on the complex points. -/
theorem isProperMap_of_isProper {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (hf : IsProper f.algebraic) : IsProperMap f.analyticMap := by
  letI : T2Space Y.analytic.space := Y.analytic.hausdorff
  apply isProperMap_iff_ultrafilter_of_t2.mpr
  refine ⟨f.analyticMap.hom.continuous, ?_⟩
  intro u y h
  obtain ⟨d, _, hy⟩ := Y.affine_covers y
  have hY : ∀ᶠ x in (u : Filter X.analytic.space), f.analyticMap x ∈ d.domain :=
    h.eventually (d.domain.isOpen.mem_nhds hy)
  obtain ⟨c, _, hX⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := u) (P := fun (c : AffineAnalyticChart X.toBase X.analytic X.points) x => x ∈ c.domain)
      X.affineCover.finite_toSet).mp (Eventually.of_forall X.affine_covers)
  have hgood := hX.and hY
  obtain ⟨x₀, hx₀⟩ := hgood.exists
  classical
  let t (x : X.analytic.space) : X.analytic.space :=
    if x ∈ c.domain ∧ f.analyticMap x ∈ d.domain then x else x₀
  have ht : t =ᶠ[(u : Filter X.analytic.space)] id :=
    hgood.mono (fun x hx => if_pos hx)
  have hT (x : X.analytic.space) : t x ∈ c.domain ∧ f.analyticMap (t x) ∈ d.domain := by
    by_cases hx : x ∈ c.domain ∧ f.analyticMap x ∈ d.domain
    · simpa only [t, if_pos hx] using hx
    · simpa only [t, if_neg hx] using hx₀
  let xFam (x : X.analytic.space) : c.domain := ⟨t x, (hT x).1⟩
  let yFam (x : X.analytic.space) : d.domain := ⟨f.analyticMap (t x), (hT x).2⟩
  let gx := chartFamily c xFam
  let gy := chartFamily d yFam
  have hyv : Tendsto yFam (u : Filter X.analytic.space) (𝓝 (⟨y, hy⟩ : d.domain)) :=
    tendsto_subtype_rng.mpr (h.congr' (ht.symm.mono fun x hx => congrArg f.analyticMap hx))
  obtain ⟨Q, hQOver, hQ⟩ := exists_valuation_map_of_tendsto u d yFam ⟨y, hy⟩ hyv
  have hgxy : gx ≫ f.algebraic = gy := by
    letI : IsSeparated Y.toBase := Y.separated
    apply hom_ext_of_evaluation Y.toBase
    · simp only [Category.assoc, f.over, gx, gy, chartFamily_over]
    · intro i
      rw [← Category.assoc]
      change (point i ≫ chartFamily c xFam) ≫ f.algebraic = point i ≫ chartFamily d yFam
      rw [point_chartFamily, point_chartFamily]
      exact (f.point_compatibility (t i)).symm
  have hComm : CommSq (germPoint u ≫ gx) (genericInclusion u) f.algebraic Q := by
    constructor
    rw [Category.assoc, hgxy, hQ]
  let S : ValuativeCommSq f.algebraic :=
    ⟨limitRing u, GermField u, germPoint u ≫ gx, Q, hComm⟩
  have hVal : ValuativeCriterion f.algebraic := by
    rw [IsProper.eq_valuativeCriterion] at hf
    exact hf.1.1.1
  letI : S.commSq.HasLift := hVal.existence S
  let L := S.commSq.lift
  have hL : genericInclusion u ≫ L = germPoint u ≫ gx := S.commSq.fac_left
  have hR : L ≫ f.algebraic = Q := S.commSq.fac_right
  have hOver : L ≫ X.toBase = valuationBase u := by
    rw [← f.over, ← Category.assoc, hR, hQOver]
  obtain ⟨x, hx, _⟩ := tendsto_of_valuationLift u t gx (point_chartFamily c xFam) L hOver hL
  exact ⟨x, tendsto_id'.mp (hx.congr' ht)⟩

#print axioms isProperMap_of_isProper

end CodexAIGC.ValuativeAnalyticProper
