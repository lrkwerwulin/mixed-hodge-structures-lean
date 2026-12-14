import CodexAIGCLocalizedAnalyticEvaluation
import Mathlib.AlgebraicGeometry.Restrict

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable (A : Type) [CommRing A] [Algebra ℂ A]
variable {T : Type} (e : T → A →ₐ[ℂ] ℂ)
variable {X : SmoothVariety} (g : Spec (CommRingCat.of A) ⟶ X.scheme)
variable (hg : g ≫ X.toBase = toComplexBase A)

/-- The actual analytic point obtained by composing a family of affine
complex points with a morphism of schemes over the complex base. -/
def affinePointFamily (t : T) : X.analytic.space :=
  X.points.symm ⟨(affinePoint A (e t)).val ≫ g, by
    rw [Category.assoc, hg]
    exact (affinePoint A (e t)).property⟩

theorem affinePointFamily_point (t : T) :
    (X.points (affinePointFamily A e g hg t)).val = (affinePoint A (e t)).val ≫ g :=
  congrArg Subtype.val (X.points.apply_symm_apply _)

theorem affinePointFamily_zariskiPoint (t : T) :
    zariskiPoint X (affinePointFamily A e g hg t) = g (affineZariskiPoint A (e t)) := by
  unfold zariskiPoint
  rw [affinePointFamily_point A e g hg]
  rfl

private theorem principalNeighborhood {c : AffineAnalyticChart X.toBase X.analytic X.points}
    (t : T) (ht : affinePointFamily A e g hg t ∈ c.domain) :
    ∃ r : A, e t r ≠ 0 ∧
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) ⊆
        (fun z : PrimeSpectrum A => g z) ⁻¹' Set.range c.embedding := by
  letI : IsOpenImmersion c.embedding := c.openImmersion
  let U : Opens (PrimeSpectrum A) := ⟨_, (IsOpenImmersion.isOpen_range c.embedding).preimage
    g.continuous⟩
  have hU : affineZariskiPoint A (e t) ∈ U := by
    change g (affineZariskiPoint A (e t)) ∈ Set.range c.embedding
    rw [← affinePointFamily_zariskiPoint A e g hg]
    exact (mem_chart_iff_zariskiPoint_mem_range c _).1 ht
  obtain ⟨_, ⟨r, rfl⟩, hr, hrU⟩ :=
    Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A)) hU
  change e t r ∉ IsLocalRing.maximalIdeal ℂ at hr
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hr
  exact ⟨r, hr, hrU⟩

variable [TopologicalSpace T]

/-- The affine family is continuous on a distinguished neighborhood on
which the underlying morphism factors through an existing analytic chart. -/
private theorem continuous_affinePointFamily_onPrincipal
    (he : ∀ a : A, Continuous fun t => e t a)
    (c : AffineAnalyticChart X.toBase X.analytic X.points) (r : A)
    (hr : (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) ⊆
      (fun z : PrimeSpectrum A => g z) ⁻¹' Set.range c.embedding) :
    Continuous (fun t : { t : T // e t r ≠ 0 } => affinePointFamily A e g hg t.val) := by
  let V := { t : T // e t r ≠ 0 }
  let j : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
  have hrange : Set.range j = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  have hJ : Set.range (j ≫ g) ⊆ Set.range c.embedding := by
    rintro _ ⟨x, rfl⟩
    have hx : j x ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) := by
      rw [← hrange]
      exact ⟨x, rfl⟩
    exact hr hx
  letI : IsOpenImmersion c.embedding := c.openImmersion
  let k := IsOpenImmersion.lift c.embedding (j ≫ g) hJ
  have hk : k ≫ c.embedding = j ≫ g := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective k
  let p (t : V) : complexBase ⟶ Spec (CommRingCat.of (Localization.Away r)) :=
    Spec.map (CommRingCat.ofHom (localizedEvaluation A e r t))
  have hp (t : V) : p t ≫ j = (affinePoint A (e t.val)).val := by
    change Spec.map (CommRingCat.ofHom (localizedEvaluation A e r t)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))) =
      Spec.map (CommRingCat.ofHom (e t.val).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, localizedEvaluation_comp]
  have hpoint (t : V) :
      p t ≫ Spec.map φ ≫ c.embedding = (X.points (affinePointFamily A e g hg t.val)).val := by
    rw [hφ, hk, ← Category.assoc, hp, affinePointFamily_point A e g hg]
  have hdomain (t : V) : affinePointFamily A e g hg t.val ∈ c.domain := by
    let q := p t ≫ Spec.map φ
    have hq : q ≫ c.embedding = _ := (Category.assoc _ _ _).trans (hpoint t)
    have hbase : q ≫ toComplexBase (chartRing c) = 𝟙 _ := by
      change q ≫ Scheme.Spec.map _ = _
      rw [← c.over, ← Category.assoc, hq]
      exact (X.points _).property
    exact (mem_chart_iff_factors c _).2 ⟨⟨q, hbase⟩, hq⟩
  let z (t : V) : c.domain := ⟨affinePointFamily A e g hg t.val, hdomain t⟩
  have hEval (t : V) (a : chartRing c) : c.evaluation (z t) a =
      localizedEvaluation A e r t (φ.hom a) := by
    have hh : Spec.map (CommRingCat.ofHom (c.evaluation (z t)).toRingHom) =
        p t ≫ Spec.map φ := by
      apply (cancel_mono c.embedding).mp
      rw [Category.assoc, hpoint]
      exact (c.point_compatibility (z t)).symm
    change Spec.map (CommRingCat.ofHom (c.evaluation (z t)).toRingHom) =
      Spec.map (CommRingCat.ofHom (localizedEvaluation A e r t)) ≫ Spec.map φ at hh
    rw [← Spec.map_comp] at hh
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hh)) a
  have hz : Continuous z := by
    apply c.euclideanTopology.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro a
    change Continuous fun t => c.evaluation (z t) a
    simp only [hEval]
    exact continuous_localizedEvaluation A e r he (φ.hom a)
  exact continuous_subtype_val.comp hz

/-- Every continuous family of affine evaluation maps stays continuous
when sent to the original analytic space by a scheme morphism. -/
theorem continuous_affinePointFamily (he : ∀ a : A, Continuous fun t => e t a) :
    Continuous (affinePointFamily A e g hg) := by
  rw [continuous_def]
  intro W hW
  apply isOpen_iff_mem_nhds.2
  intro t ht
  obtain ⟨c, _, hc⟩ := X.affine_covers (affinePointFamily A e g hg t)
  obtain ⟨r, hr0, hr⟩ := principalNeighborhood A e g hg t hc
  let V : Set T := {u | e u r ≠ 0}
  have hV : IsOpen V := (isClosed_eq (he r) continuous_const).isOpen_compl
  have hcont : Continuous (fun u : V => affinePointFamily A e g hg u.val) :=
    continuous_affinePointFamily_onPrincipal A e g hg he c r hr
  have hO : IsOpen (Subtype.val '' ((fun u : V => affinePointFamily A e g hg u.val) ⁻¹' W)) :=
    hV.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage hcont)
  exact Filter.mem_of_superset (hO.mem_nhds ⟨⟨t, hr0⟩, ht, rfl⟩)
    (by rintro _ ⟨u, hu, rfl⟩; exact hu)

#print axioms continuous_affinePointFamily

end CodexAIGC.AffineAnalyticPoints
