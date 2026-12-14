import CodexAIGCUltrafilterChartReindex
import CodexAIGCAnalyticZariskiPoint
import Mathlib.AlgebraicGeometry.ValuativeCriterion

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.AffineAnalyticPoints CodexAIGC.ProductRingPointFamilies
open CodexAIGC.ComplexUltrafilter CodexAIGC.UltrafilterChartReindex

namespace CodexAIGC.ValuationLiftConvergence

variable {I : Type} (u : Ultrafilter I)

abbrev valuationSpec := Spec (CommRingCat.of (limitRing u))

abbrev genericInclusion : Spec (CommRingCat.of (GermField u)) ⟶ valuationSpec u :=
  Spec.map (CommRingCat.ofHom (algebraMap (limitRing u) (GermField u)))

abbrev specialInclusion : complexBase ⟶ valuationSpec u :=
  Spec.map (CommRingCat.ofHom (standardPart u))

abbrev valuationBase : valuationSpec u ⟶ complexBase :=
  Spec.map (CommRingCat.ofHom (constant u))

theorem specialInclusion_over : specialInclusion u ≫ valuationBase u = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (standardPart u)) ≫
    Spec.map (CommRingCat.ofHom (constant u)) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (standardPart u).comp (constant u) = RingHom.id ℂ :=
    RingHom.ext (standardPart_constant u)
  rw [h]
  exact Scheme.Spec.map_id _

private theorem specialInclusion_closedPoint :
    specialInclusion u (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint (limitRing u) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (standardPart u) (IsLocalRing.maximalIdeal ℂ) =
    IsLocalRing.maximalIdeal (limitRing u)
  rw [IsLocalRing.maximalIdeal_eq_bot]
  exact IsLocalRing.ker_eq_maximalIdeal (standardPart u)
    (fun z => ⟨constant u z, standardPart_constant u z⟩)

private theorem chart_eval_eq_of_factor {X : SmoothVariety}
    (c : AffineAnalyticChart X.toBase X.analytic X.points) (z : c.domain)
    {B : Type} [CommRing B] (φ : CommRingCat.of (chartRing c) ⟶ CommRingCat.of B) (e : B →+* ℂ)
    (h : (Spec.map (CommRingCat.ofHom e) ≫ Spec.map φ) ≫ c.embedding = (X.points z.val).val) :
    ∀ a, c.evaluation z a = e (φ.hom a) := by
  letI : IsOpenImmersion c.embedding := c.openImmersion
  have he : Spec.map (CommRingCat.ofHom (c.evaluation z).toRingHom) =
      Spec.map (CommRingCat.ofHom e) ≫ Spec.map φ := by
    apply (cancel_mono c.embedding).mp
    exact (c.point_compatibility z).symm.trans h.symm
  rw [← Spec.map_comp] at he
  intro a
  have he' := Spec.map_injective he
  exact congrArg (fun q : CommRingCat.of (chartRing c) ⟶ CommRingCat.of ℂ => q.hom a) he'

/-- The special point of a valuative extension is an analytic limit of the
original family of complex points. -/
theorem tendsto_of_valuationLift {X : SmoothVariety} (x : I → X.analytic.space)
    (g : spec I ⟶ X.scheme) (hpoint : ∀ i, point i ≫ g = (X.points (x i)).val)
    (L : valuationSpec u ⟶ X.scheme) (hOver : L ≫ X.toBase = valuationBase u)
    (hL : genericInclusion u ≫ L = germPoint u ≫ g) :
    ∃ y : X.analytic.space, Tendsto x (u : Filter I) (𝓝 y) ∧
      (X.points y).val = specialInclusion u ≫ L := by
  let p : ComplexPoint X.toBase := ⟨specialInclusion u ≫ L, by
    rw [Category.assoc, hOver, specialInclusion_over]⟩
  let y := X.points.symm p
  have hyPoint : (X.points y).val = specialInclusion u ≫ L :=
    congrArg Subtype.val (X.points.apply_symm_apply p)
  obtain ⟨c, _, hy⟩ := X.affine_covers y
  letI : IsOpenImmersion c.embedding := c.openImmersion
  have hClosed : L (IsLocalRing.closedPoint (limitRing u)) ∈ Set.range c.embedding := by
    have hz := (mem_chart_iff_zariskiPoint_mem_range c y).mp hy
    unfold zariskiPoint at hz
    rw [hyPoint, Scheme.Hom.comp_apply, specialInclusion_closedPoint] at hz
    exact hz
  have hLRange : Set.range L ⊆ Set.range c.embedding := by
    rintro _ ⟨z, rfl⟩
    exact (IsLocalRing.specializes_closedPoint z).mem_open
      ((IsOpenImmersion.isOpen_range c.embedding).preimage L.continuous) hClosed
  let Lc := IsOpenImmersion.lift c.embedding L hLRange
  have hLc : Lc ≫ c.embedding = L := IsOpenImmersion.lift_fac _ _ _
  have hGeneric : g (germPoint u (genericPoint u)) ∈ Set.range c.embedding := by
    have h := congrArg (fun k : Spec (CommRingCat.of (GermField u)) ⟶ X.scheme => k (genericPoint u)) hL
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
    exact h ▸ hLRange ⟨genericInclusion u (genericPoint u), rfl⟩
  obtain ⟨s, k, hs, hk⟩ := exists_reindex_factors u g c hGeneric
  obtain ⟨φ, hφ⟩ := Spec.map_surjective k
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective Lc
  have hκ : germPoint u ≫ k = genericInclusion u ≫ Lc := by
    apply (cancel_mono c.embedding).mp
    rw [Category.assoc, Category.assoc, hk, hLc, hL, ← Category.assoc, germPoint_comp_reindex u s hs]
  have hRing : φ ≫ CommRingCat.ofHom (Germ.coeRingHom (u : Filter I)) =
      ψ ≫ CommRingCat.ofHom (algebraMap (limitRing u) (GermField u)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hφ, hψ]
    exact hκ
  have hEvalInGerm (a : chartRing c) : (φ.hom a : GermField u) = (ψ.hom a : GermField u) :=
    congrArg (fun f : CommRingCat.of (chartRing c) ⟶ CommRingCat.of (GermField u) => f.hom a) hRing
  have hyEval (a : chartRing c) : c.evaluation ⟨y, hy⟩ a = standardPart u (ψ.hom a) := by
    apply chart_eval_eq_of_factor c ⟨y, hy⟩ ψ (standardPart u)
    rw [hψ, Category.assoc, hLc, hyPoint]
  have hxFact (i : I) : (point i ≫ k) ≫ c.embedding = (X.points (x (s i))).val := by
    rw [Category.assoc, hk, ← Category.assoc, point_comp_reindex, hpoint]
  have hx (i : I) : x (s i) ∈ c.domain := by
    apply (mem_chart_iff_factors c (x (s i))).mpr
    refine ⟨⟨point i ≫ k, ?_⟩, hxFact i⟩
    change (point i ≫ k) ≫ toComplexBase (chartRing c) = _
    have hc : c.embedding ≫ X.toBase = toComplexBase (chartRing c) := c.over
    rw [← hc, ← Category.assoc, hxFact]
    exact (X.points (x (s i))).property
  let z (i : I) : c.domain := ⟨x (s i), hx i⟩
  have hxEval (i : I) (a : chartRing c) :
      c.evaluation (z i) a = φ.hom a i := by
    apply chart_eval_eq_of_factor c (z i) φ (evaluation i).toRingHom
    change (point i ≫ Spec.map φ) ≫ c.embedding = _
    rw [hφ]
    exact hxFact i
  have ht : Tendsto z (u : Filter I) (𝓝 (⟨y, hy⟩ : c.domain)) := by
    apply c.euclideanTopology.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    change Tendsto (fun i => c.evaluation (z i) a) (u : Filter I) (𝓝 (c.evaluation ⟨y, hy⟩ a))
    simp only [hxEval, hyEval]
    apply Germ.coe_tendsto.mp
    rw [hEvalInGerm]
    exact germ_tendsto_standardPart u (ψ.hom a)
  have hT : Tendsto (fun i => x (s i)) (u : Filter I) (𝓝 y) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  exact ⟨y, hT.congr' (hs.mono fun i hi => congrArg x hi), hyPoint⟩

#print axioms tendsto_of_valuationLift

end CodexAIGC.ValuationLiftConvergence
