import CodexAIGCAffineAnalyticPoints
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The underlying scheme point of an affine complex-valued point. -/
abbrev affineZariskiPoint (e : A →ₐ[ℂ] ℂ) : PrimeSpectrum A :=
  PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint ℂ)

theorem affineZariskiPoint_mem_zeroLocus (e : A →ₐ[ℂ] ℂ) (I : Ideal A) :
    affineZariskiPoint A e ∈ PrimeSpectrum.zeroLocus (I : Set A) ↔
      ∀ a ∈ I, e a = 0 := by
  change (∀ a ∈ I, e a ∈ IsLocalRing.maximalIdeal ℂ) ↔ _
  simp only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- A family whose individual evaluations are continuous defines a
continuous family of Zariski points in the affine scheme. -/
theorem continuous_affineZariskiPoint {T : Type} [TopologicalSpace T]
    (e : T → A →ₐ[ℂ] ℂ) (he : ∀ a : A, Continuous fun t => e t a) :
    Continuous (fun t => affineZariskiPoint A (e t)) := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).1 hZ
  have hEq : (fun t => affineZariskiPoint A (e t)) ⁻¹' PrimeSpectrum.zeroLocus (I : Set A) =
      ⋂ a : I, {t : T | e t a.val = 0} := by
    ext t
    rw [Set.mem_preimage, affineZariskiPoint_mem_zeroLocus]
    simp
  rw [hEq]
  exact isClosed_iInter (fun a => isClosed_eq (he a.val) continuous_const)

/-- The predefined analytic point dictionary gives a map to the underlying
scheme, by evaluation at the point of the complex base. -/
def zariskiPoint (X : SmoothVariety) (x : X.analytic.space) : X.scheme :=
  (X.points x).val (IsLocalRing.closedPoint ℂ)

theorem zariskiPoint_on_chart {X : SmoothVariety}
    (c : AffineAnalyticChart X.toBase X.analytic X.points) (x : c.domain) :
    zariskiPoint X x.val = c.embedding (affineZariskiPoint _ (c.evaluation x)) := by
  unfold zariskiPoint
  rw [c.point_compatibility x]
  rfl

theorem continuous_zariskiPoint (X : SmoothVariety) : Continuous (zariskiPoint X) := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨c, _, hc⟩ := X.affine_covers x
  have hz : Continuous (fun t : c.domain => zariskiPoint X t.val) := by
    have hEq : (fun t : c.domain => zariskiPoint X t.val) =
        fun t => c.embedding (affineZariskiPoint _ (c.evaluation t)) :=
      funext (zariskiPoint_on_chart c)
    rw [hEq]
    exact c.embedding.continuous.comp
      (continuous_affineZariskiPoint (chartRing c) c.evaluation
        (fun a => (continuous_apply a).comp c.euclideanTopology.continuous))
  have hO : IsOpen (Subtype.val '' ((fun t : c.domain => zariskiPoint X t.val) ⁻¹' U)) :=
    c.domain.2.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hz)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨⟨x, hc⟩, hx, rfl⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ht

/-- The actual analytic chart domain is exactly the inverse image of its
affine Zariski open in the underlying scheme. -/
theorem mem_chart_iff_zariskiPoint_mem_range {X : SmoothVariety}
    (c : AffineAnalyticChart X.toBase X.analytic X.points) (x : X.analytic.space) :
    x ∈ c.domain ↔ zariskiPoint X x ∈ Set.range c.embedding := by
  constructor
  · intro hx
    exact ⟨affineZariskiPoint _ (c.evaluation ⟨x, hx⟩), (zariskiPoint_on_chart c ⟨x, hx⟩).symm⟩
  · intro hx
    letI : IsOpenImmersion c.embedding := c.openImmersion
    let p := (X.points x).val
    have hp : Set.range p ⊆ Set.range c.embedding := by
      rintro _ ⟨t, rfl⟩
      have ht : t = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      rw [ht]
      exact hx
    let g := IsOpenImmersion.lift c.embedding p hp
    have hg : g ≫ c.embedding = p := IsOpenImmersion.lift_fac _ _ _
    have hbase : g ≫ toComplexBase (chartRing c) = 𝟙 _ := by
      change g ≫ Scheme.Spec.map _ = _
      rw [← c.over, ← Category.assoc, hg]
      exact (X.points x).property
    exact (mem_chart_iff_factors c x).2 ⟨⟨g, hbase⟩, hg⟩

#print axioms continuous_affineZariskiPoint
#print axioms continuous_zariskiPoint
#print axioms mem_chart_iff_zariskiPoint_mem_range

end CodexAIGC.AffineAnalyticPoints
