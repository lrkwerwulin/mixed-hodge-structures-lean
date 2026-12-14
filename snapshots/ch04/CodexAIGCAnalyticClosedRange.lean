import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Comparison of Zariski and analytic images of closed immersions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Topology

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace AnalyticClosedRange

/-- The underlying scheme point of a complex point. -/
def schemePoint (X : SmoothVariety) (x : X.analytic.space) : X.scheme :=
  (X.points x).val (IsLocalRing.closedPoint ℂ)

variable {X : SmoothVariety}

private abbrev ChartRing (C : AffineAnalyticChart X.toBase X.analytic X.points) :=
  MvPolynomial (Fin C.ambient) ℂ ⧸ C.relations

private def chartPoint (C : AffineAnalyticChart X.toBase X.analytic X.points)
    (u : C.domain) : PrimeSpectrum (ChartRing C) :=
  PrimeSpectrum.comap (C.evaluation u).toRingHom (IsLocalRing.closedPoint ℂ)

private theorem continuous_chartPoint (C : AffineAnalyticChart X.toBase X.analytic X.points) :
    Continuous (chartPoint C) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2
  rintro _ ⟨r, rfl⟩
  have hr : Continuous (fun u : C.domain => C.evaluation u r) :=
    (continuous_apply r).comp C.euclideanTopology.continuous
  have h : chartPoint C ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (ChartRing C))) =
      (fun u : C.domain => C.evaluation u r) ⁻¹' ({0} : Set ℂ)ᶜ := by
    ext u
    change chartPoint C u ∈ PrimeSpectrum.basicOpen r ↔ C.evaluation u r ∉ ({0} : Set ℂ)
    rw [PrimeSpectrum.mem_basicOpen]
    change C.evaluation u r ∉ IsLocalRing.maximalIdeal ℂ ↔ _
    simp [IsLocalRing.maximalIdeal_eq_bot]
  rw [h]
  exact isClosed_singleton.isOpen_compl.preimage hr

private theorem schemePoint_onChart (C : AffineAnalyticChart X.toBase X.analytic X.points)
    (u : C.domain) : schemePoint X u.val = C.embedding (chartPoint C u) := by
  unfold schemePoint
  rw [C.point_compatibility, Scheme.Hom.comp_apply]
  rfl

theorem continuous_schemePoint (X : SmoothVariety) : Continuous (schemePoint X) := by
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨C, _, hx⟩ := X.affine_covers x
  have hC : ContinuousOn (schemePoint X) C.domain := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun u : C.domain => schemePoint X u.val)
    simp only [schemePoint_onChart C]
    have h : Continuous (chartPoint C : C.domain → ↑(Spec (CommRingCat.of (ChartRing C)))) :=
      continuous_chartPoint C
    exact C.embedding.continuous.comp h
  exact (hC x hx).continuousAt (C.domain.isOpen.mem_nhds hx)

theorem schemePoint_natural {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (x : X.analytic.space) : schemePoint Y (f.analyticMap x) = f.algebraic (schemePoint X x) := by
  unfold schemePoint
  rw [f.point_compatibility, Scheme.Hom.comp_apply]

theorem injective_of_isClosedImmersion {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    [IsClosedImmersion f.algebraic] : Function.Injective f.analyticMap := by
  intro x y h
  apply X.points.injective
  apply Subtype.ext
  apply (cancel_mono f.algebraic).1
  rw [← f.point_compatibility, ← f.point_compatibility, h]

/-- A complex point whose underlying point lies in a closed image lifts to that image. -/
private theorem lift_point_of_mem_range {S T : Scheme} (f : S ⟶ T) [IsClosedImmersion f]
    (p : complexBase ⟶ T) (hp : p (IsLocalRing.closedPoint ℂ) ∈ Set.range f) :
    ∃ q : complexBase ⟶ S, q ≫ f = p := by
  haveI : Surjective (pullback.snd f p) := ⟨fun t => by
    apply Set.mem_range.1
    rw [Scheme.Pullback.range_snd]
    change p t ∈ Set.range f
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hp⟩
  letI : IsIso (pullback.snd f p) := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.snd f p) ≫ pullback.fst f p, ?_⟩
  rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem range_eq_preimage {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    [IsClosedImmersion f.algebraic] :
    Set.range f.analyticMap = schemePoint Y ⁻¹' Set.range f.algebraic := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change schemePoint Y (f.analyticMap x) ∈ Set.range f.algebraic
    rw [schemePoint_natural]
    exact Set.mem_range_self _
  · intro hy
    obtain ⟨q, hq⟩ := lift_point_of_mem_range f.algebraic (Y.points y).val hy
    have hqbase : q ≫ X.toBase = 𝟙 _ := by
      rw [← f.over, ← Category.assoc, hq]
      exact (Y.points y).property
    let x := X.points.symm ⟨q, hqbase⟩
    have hx : X.points x = ⟨q, hqbase⟩ := X.points.apply_symm_apply _
    refine ⟨x, Y.points.injective (Subtype.ext ?_)⟩
    rw [f.point_compatibility, hx]
    exact hq

theorem isClosed_range {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    [IsClosedImmersion f.algebraic] : IsClosed (Set.range f.analyticMap) := by
  rw [range_eq_preimage]
  exact (f.algebraic.isClosedEmbedding.isClosed_range).preimage (continuous_schemePoint Y)

end AnalyticClosedRange
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
