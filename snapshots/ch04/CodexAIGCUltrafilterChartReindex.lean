import CodexAIGCComplexUltrafilterValuation
import CodexAIGCProductRingPointFamilies
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.AlgebraicGeometry.Restrict

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.AffineAnalyticPoints CodexAIGC.ProductRingPointFamilies
open CodexAIGC.ComplexUltrafilter

namespace CodexAIGC.UltrafilterChartReindex

variable {I : Type} (u : Ultrafilter I)

abbrev germPoint : Spec (CommRingCat.of (GermField u)) ⟶ spec I :=
  Spec.map (CommRingCat.ofHom (Germ.coeRingHom (u : Filter I)))

abbrev genericPoint : PrimeSpectrum (GermField u) := IsLocalRing.closedPoint _

private def precompose (s : I → I) : (I → ℂ) →+* (I → ℂ) :=
  RingHom.pi (fun i => (evaluation (s i)).toRingHom)

/-- The map of product-ring spectra induced by changing the index. -/
def reindex (s : I → I) : spec I ⟶ spec I :=
  Spec.map (CommRingCat.ofHom (precompose s))

theorem point_comp_reindex (s : I → I) (i : I) :
    point i ≫ reindex s = point (s i) := by
  change Spec.map (CommRingCat.ofHom (evaluation i).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (precompose s)) =
      Spec.map (CommRingCat.ofHom (evaluation (s i)).toRingHom)
  rw [← Spec.map_comp]
  rfl

theorem germPoint_comp_reindex (s : I → I) (hs : s =ᶠ[(u : Filter I)] id) :
    germPoint u ≫ reindex s = germPoint u := by
  change Spec.map (CommRingCat.ofHom (Germ.coeRingHom (u : Filter I))) ≫
      Spec.map (CommRingCat.ofHom (precompose s)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have he : (Germ.coeRingHom (u : Filter I)).comp (precompose s) =
      (Germ.coeRingHom (u : Filter I) : (I → ℂ) →+* GermField u) := by
    ext r
    exact Germ.coe_eq.mpr (hs.mono fun i hi => congrArg r hi)
  rw [he]

/-- If the ultrafilter point lands in an affine chart, changing its
representatives outside an ultrafilter-large set puts the entire family
in that chart. -/
theorem exists_reindex_factors {X : SmoothVariety}
    (g : spec I ⟶ X.scheme)
    (c : AffineAnalyticChart X.toBase X.analytic X.points)
    (hg : g (germPoint u (genericPoint u)) ∈ Set.range c.embedding) :
    ∃ (s : I → I) (k : spec I ⟶ Spec (CommRingCat.of (chartRing c))),
      s =ᶠ[(u : Filter I)] id ∧ k ≫ c.embedding = reindex s ≫ g := by
  letI : IsOpenImmersion c.embedding := c.openImmersion
  let V : Opens (PrimeSpectrum (I → ℂ)) := ⟨_, (IsOpenImmersion.isOpen_range c.embedding).preimage g.continuous⟩
  have hV : germPoint u (genericPoint u) ∈ V := hg
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := Opens.isBasis_iff_nbhd.mp
    (PrimeSpectrum.isBasis_basic_opens (R := I → ℂ)) hV
  change (r : GermField u) ∉ IsLocalRing.maximalIdeal (GermField u) at hr
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hr
  have hlarge : ∀ᶠ i in (u : Filter I), r i ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun h => hr (Germ.coe_eq.mpr h))
  obtain ⟨i₀, hr₀⟩ := hlarge.exists
  classical
  let s (i : I) : I := if r i ≠ 0 then i else i₀
  have hs : s =ᶠ[(u : Filter I)] id := hlarge.mono (fun i hi => if_pos hi)
  have hgood (i : I) : r (s i) ≠ 0 := by
    by_cases hi : r i ≠ 0
    · simpa only [s, if_pos hi] using hi
    · simpa only [s, if_neg hi] using hr₀
  have hunit : IsUnit (precompose s r) :=
    Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hgood i))
  have hR : Set.range (reindex s ≫ g) ⊆ Set.range c.embedding := by
    rintro _ ⟨z, rfl⟩
    have hz : reindex s z ∈ PrimeSpectrum.basicOpen r := by
      change precompose s r ∉ z.asIdeal
      intro hz
      exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hunit)
    exact hsub hz
  let k := IsOpenImmersion.lift c.embedding (reindex s ≫ g) hR
  exact ⟨s, k, hs, IsOpenImmersion.lift_fac _ _ _⟩

#print axioms germPoint_comp_reindex
#print axioms exists_reindex_factors

end CodexAIGC.UltrafilterChartReindex
