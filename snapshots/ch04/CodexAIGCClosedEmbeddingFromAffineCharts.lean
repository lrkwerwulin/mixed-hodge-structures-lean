import CodexAIGCContinuousAffinePointFamilies
import CodexAIGCClosedImmersionAnalyticRange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

private theorem affinePoint_quotient_lift {A : Type} [CommRing A] [Algebra ℂ A]
    (e : A →ₐ[ℂ] ℂ) (I : Ideal A) (h : ∀ a ∈ I, e a = 0) :
    (affinePoint (A ⧸ I) (Ideal.Quotient.liftₐ I e h)).val ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = (affinePoint A e).val := by
  let d := Ideal.Quotient.liftₐ I e h
  change Spec.map (CommRingCat.ofHom d.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
    Spec.map (CommRingCat.ofHom e.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have he : d.toRingHom.comp (Ideal.Quotient.mk I) = e.toRingHom :=
    congrArg AlgHom.toRingHom (Ideal.Quotient.liftₐ_comp I e h)
  rw [he]

private theorem continuous_quotientEvaluation {A T : Type} [CommRing A] [Algebra ℂ A]
    [TopologicalSpace T] (e : T → A →ₐ[ℂ] ℂ) (I : Ideal A)
    (h : ∀ t : T, ∀ a ∈ I, e t a = 0)
    (he : ∀ a : A, Continuous fun t => e t a) (b : A ⧸ I) :
    Continuous (fun t => Ideal.Quotient.liftₐ I (e t) (h t) b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have heval (t : T) : Ideal.Quotient.liftₐ I (e t) (h t) (Ideal.Quotient.mk I a) = e t a :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I (e t) (h t)) a
  rw [funext heval]
  exact he a

variable {X Y : SmoothVariety} (f : VarietyMorphism X Y)

private abbrev ImageChart (c : AffineAnalyticChart Y.toBase Y.analytic Y.points) :=
  {y : Set.range f.analyticMap // y.val ∈ c.domain}

private def chartPoint {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    (y : ImageChart f c) : c.domain :=
  ⟨y.val.val, y.property⟩

private abbrev ImageDefinedBy (c : AffineAnalyticChart Y.toBase Y.analytic Y.points)
    (I : Ideal (chartRing c)) :=
  {x : c.domain | x.val ∈ Set.range f.analyticMap} =
    {x : c.domain | ∀ a ∈ I, c.evaluation x a = 0}

private theorem chartEvaluation_vanishes {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    {I : Ideal (chartRing c)} (hI : ImageDefinedBy f c I) (y : ImageChart f c) :
    ∀ a ∈ I, c.evaluation (chartPoint f y) a = 0 := by
  have h : chartPoint f y ∈ {x : c.domain | x.val ∈ Set.range f.analyticMap} := y.val.property
  rw [hI] at h
  exact h

private def quotientEvaluation {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    {I : Ideal (chartRing c)} (hI : ImageDefinedBy f c I)
    (y : ImageChart f c) : (chartRing c ⧸ I) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ I (c.evaluation (chartPoint f y)) (chartEvaluation_vanishes f hI y)

private theorem continuous_chartEvaluation {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    (a : chartRing c) : Continuous (fun y : ImageChart f c => c.evaluation (chartPoint f y) a) := by
  have h : Continuous (chartPoint f (c := c)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ((continuous_apply a).comp c.euclideanTopology.continuous).comp h

private theorem continuous_quotientChartEvaluation
    {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    {I : Ideal (chartRing c)} (hI : ImageDefinedBy f c I) (b : chartRing c ⧸ I) :
    Continuous (fun y : ImageChart f c => quotientEvaluation f hI y b) :=
  continuous_quotientEvaluation
    (fun y : ImageChart f c => c.evaluation (chartPoint f y)) I
    (chartEvaluation_vanishes f hI) (continuous_chartEvaluation f) b

private abbrev quotientInclusion {A : Type} [CommRing A] (I : Ideal A) :
    Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

private theorem quotientChartPoint_factor
    {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    {I : Ideal (chartRing c)} (hI : ImageDefinedBy f c I) (y : ImageChart f c) :
    (affinePoint (chartRing c ⧸ I) (quotientEvaluation f hI y)).val ≫ quotientInclusion I =
      (affinePoint (chartRing c) (c.evaluation (chartPoint f y))).val :=
  affinePoint_quotient_lift _ I (chartEvaluation_vanishes f hI y)

private def chartLift {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    {I : Ideal (chartRing c)} (hI : ImageDefinedBy f c I)
    (g : Spec (CommRingCat.of (chartRing c ⧸ I)) ⟶ X.scheme)
    (hg : g ≫ X.toBase = toComplexBase (chartRing c ⧸ I)) :
    ImageChart f c → X.analytic.space :=
  affinePointFamily (chartRing c ⧸ I) (quotientEvaluation f hI) g hg

private theorem continuous_chartLift {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    {I : Ideal (chartRing c)} (hI : ImageDefinedBy f c I)
    (g : Spec (CommRingCat.of (chartRing c ⧸ I)) ⟶ X.scheme)
    (hg : g ≫ X.toBase = toComplexBase (chartRing c ⧸ I)) :
    Continuous (chartLift f hI g hg) := by
  unfold chartLift
  exact continuous_affinePointFamily _ _ _ _ (continuous_quotientChartEvaluation f hI)

private theorem chartLift_comp {c : AffineAnalyticChart Y.toBase Y.analytic Y.points}
    {I : Ideal (chartRing c)} (hI : ImageDefinedBy f c I)
    (g : Spec (CommRingCat.of (chartRing c ⧸ I)) ⟶ X.scheme)
    (hg : g ≫ X.toBase = toComplexBase (chartRing c ⧸ I))
    (hf : g ≫ f.algebraic = quotientInclusion I ≫ c.embedding)
    (y : ImageChart f c) : f.analyticMap (chartLift f hI g hg y) = y.val.val := by
  apply Y.points.injective
  apply Subtype.ext
  have h := affinePointFamily_point (chartRing c ⧸ I) (quotientEvaluation f hI) g hg y
  change (X.points (chartLift f hI g hg y)).val = _ at h
  rw [f.point_compatibility, h, Category.assoc, hf, ← Category.assoc,
    quotientChartPoint_factor f hI y]
  exact (c.point_compatibility (chartPoint f y)).symm

variable [IsClosedImmersion f.algebraic]

private abbrev imageEquiv : X.analytic.space ≃ Set.range f.analyticMap :=
  Equiv.ofInjective f.analyticMap (closedImmersion_analyticMap_injective f)

private theorem continuous_imageInverse_onChart
    (c : AffineAnalyticChart Y.toBase Y.analytic Y.points) :
    Continuous (fun y : ImageChart f c => (imageEquiv f).symm y.val) := by
  obtain ⟨I, E, hE, hI⟩ := closedImmersion_analyticRange_chartIdeal f c
  let g : Spec (CommRingCat.of (chartRing c ⧸ I)) ⟶ X.scheme :=
    E.inv ≫ pullback.fst f.algebraic c.embedding
  have hback : g ≫ f.algebraic = quotientInclusion I ≫ c.embedding := by
    change (E.inv ≫ pullback.fst f.algebraic c.embedding) ≫ f.algebraic = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hE, E.inv_hom_id_assoc]
  have hg : g ≫ X.toBase = toComplexBase (chartRing c ⧸ I) := by
    rw [← f.over, ← Category.assoc, hback, Category.assoc, c.over]
    exact quotient_over_complex I
  have hEq : (fun y : ImageChart f c => (imageEquiv f).symm y.val) = chartLift f hI g hg := by
    funext y
    apply closedImmersion_analyticMap_injective f
    exact (congrArg Subtype.val ((imageEquiv f).apply_symm_apply y.val)).trans
      (chartLift_comp f hI g hg hback y).symm
  rw [hEq]
  exact continuous_chartLift f hI g hg


private theorem continuous_imageInverse : Continuous (imageEquiv f).symm := by
  rw [continuous_def]
  intro W hW
  apply isOpen_iff_mem_nhds.2
  intro y hy
  obtain ⟨c, _, hc⟩ := Y.affine_covers y.val
  let U : Set (Set.range f.analyticMap) := {z | z.val ∈ c.domain}
  have hU : IsOpen U := c.domain.2.preimage continuous_subtype_val
  have hcont : Continuous (fun t : U => (imageEquiv f).symm t.val) :=
    continuous_imageInverse_onChart f c
  have hO : IsOpen (Subtype.val '' ((fun t : U => (imageEquiv f).symm t.val) ⁻¹' W)) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage hcont)
  exact Filter.mem_of_superset (hO.mem_nhds ⟨⟨y, hc⟩, hy, rfl⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact hx)

/-- The actual analytic map of the algebraic closed immersion is a closed
embedding, using the given analytic topologies on both varieties. -/
theorem closedImmersion_analytic_isClosedEmbedding :
    IsClosedEmbedding f.analyticMap := by
  let e : X.analytic.space ≃ₜ Set.range f.analyticMap :=
    { toEquiv := imageEquiv f
      continuous_toFun := f.analyticMap.hom.continuous.subtype_mk _
      continuous_invFun := continuous_imageInverse f }
  exact ⟨IsEmbedding.subtypeVal.comp e.isEmbedding, closedImmersion_analyticRange_closed f⟩

#print axioms closedImmersion_analytic_isClosedEmbedding

end CodexAIGC.AffineAnalyticPoints
