import CodexAIGCStacksTopologicalKrullDimensionAt0055
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
SPDX-License-Identifier: Apache-2.0

The genuine point-local shrinking step (Step A) of fixed-c496 Stacks 00QE,
RelativeDimension/QuasiFinite.lean.  All fibers remain the actual native
`p.ResidueField ⊗[R] S`.  We use native431 denominator clearing and native tensor
localization instead of re-proving those mechanisms.  The dimension hypothesis
is at the original fiber point, and the conclusion constructs a localization
whose entire fiber has exactly that dimension.  An ambient upper bound is not
used in place of that point-local hypothesis.

This source-only packet does not yet provide the normalization, residue-field
descent and quasi-finite-locus assembly of all of 00QE, or the adapted standard
prime construction of 0520/052E/057K/057L.  No native/kernel acceptance is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TopologicalSpace Algebra
open scoped TensorProduct

namespace CodexAIGC.Stacks.RelativeDimensionLocalization431

/-- The same literal fiber map as in the fixed 00QE source. -/
def fiberMap (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] : S →+* p.Fiber S :=
  (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom

/-- Native431 clears denominators of a fiber element by an element of R outside
p.  Its image is a unit of the original residue field. -/
theorem exists_fiberMap_eq_unit_smul
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (a : p.Fiber S) :
    ∃ (g : S) (c : p.ResidueField), IsUnit c ∧ fiberMap R S p g = c • a := by
  obtain ⟨r, hr, g, hg⟩ := Ideal.Fiber.exists_smul_eq_one_tmul p a
  refine ⟨g, algebraMap R p.ResidueField r, ?_, ?_⟩
  · exact isUnit_iff_ne_zero.mpr fun h => hr (Ideal.algebraMap_residueField_eq_zero.mp h)
  · change (1 : p.ResidueField) ⊗ₜ[R] g = (algebraMap R p.ResidueField r) • a
    rw [IsScalarTower.algebraMap_smul]
    exact hg.symm

/-- The spectrum of the actual fiber of S[1/g] is homeomorphic to the actual
basic open D(1 tensor g) in the original fiber. -/
def fiberLocalizationHomeomorph
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (g : S) :
    PrimeSpectrum (p.Fiber (Localization.Away g)) ≃ₜ
      (PrimeSpectrum.basicOpen (fiberMap R S p g) : Set (PrimeSpectrum (p.Fiber S))) := by
  let e : p.Fiber (Localization.Away g) ≃ₐ[p.ResidueField]
      Localization.Away (fiberMap R S p g) :=
    IsLocalization.Away.tensorProductEquivTMulRight R p.ResidueField g (Localization.Away g)
  let h0 := PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv
  have h1 := (PrimeSpectrum.localization_away_isOpenEmbedding
    (Localization.Away (fiberMap R S p g)) (fiberMap R S p g)).isEmbedding.toHomeomorph
  have h2 := Homeomorph.setCongr (PrimeSpectrum.localization_away_comap_range
    (Localization.Away (fiberMap R S p g)) (fiberMap R S p g))
  exact h0.trans (h1.trans h2)

/-- Every open neighborhood of the original fiber point contains a basic open
defined by the image of an element of the original S, still containing that point. -/
theorem exists_image_basicOpen_subset
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (qbar : PrimeSpectrum (p.Fiber S))
    (U : Set (PrimeSpectrum (p.Fiber S))) (hU : IsOpen U) (hq : qbar ∈ U) :
    ∃ g : S, qbar ∈ (PrimeSpectrum.basicOpen (fiberMap R S p g) : Set _) ∧
      (PrimeSpectrum.basicOpen (fiberMap R S p g) : Set _) ⊆ U := by
  classical
  set I := PrimeSpectrum.vanishingIdeal Uᶜ with hI
  have hZ : Uᶜ = PrimeSpectrum.zeroLocus (I : Set (p.Fiber S)) := by
    rw [hI, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, (hU.isClosed_compl).closure_eq]
  have hInotle : ¬ I ≤ qbar.asIdeal := by
    intro hle
    have hmem : qbar ∈ Uᶜ := by
      rw [hZ]
      exact fun x hx => hle hx
    exact hmem hq
  obtain ⟨a, haI, haq⟩ := Set.not_subset.mp hInotle
  obtain ⟨g, c, hcunit, hgeq⟩ := exists_fiberMap_eq_unit_smul R S p a
  refine ⟨g, ?_, ?_⟩
  · change fiberMap R S p g ∉ qbar.asIdeal
    rw [hgeq, Algebra.smul_def]
    intro h
    rcases qbar.isPrime.mem_or_mem h with h1 | h2
    · exact qbar.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (hcunit.map _))
    · exact haq h2
  · have hgI : fiberMap R S p g ∈ I := by
      rw [hgeq, Algebra.smul_def]
      exact I.mul_mem_left _ haI
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
    rw [Set.compl_subset_comm, hZ]
    apply PrimeSpectrum.zeroLocus_anti_mono
    simpa using hgI

private theorem subspace_dimension_mono {X : Type*} [TopologicalSpace X]
    {A B : Set X} (h : A ⊆ B) : topologicalKrullDim A ≤ topologicalKrullDim B := by
  let f : A → B := fun x => ⟨x.1, h x.2⟩
  have hf : IsInducing f := IsInducing.subtypeVal.of_comp_iff.mp
    (show IsInducing ((Subtype.val : B → X) ∘ f) from IsInducing.subtypeVal)
  exact hf.topologicalKrullDim_le

/-- Actual Step A of 00QE.  The point-local dimension at qbar is attained on an
open neighborhood, then on an image basic open, hence on the actual fiber of S_g.
There is no finite-type, Noetherian, Henselian or desired-map hypothesis. -/
theorem exists_localization_fiber_dimension_eq
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (q : PrimeSpectrum S) (p : Ideal R) [p.IsPrime]
    (qbar : PrimeSpectrum (p.Fiber S))
    (hqbar : PrimeSpectrum.comap (fiberMap R S p) qbar = q)
    (n : ℕ)
    (hdim : CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt
      (PrimeSpectrum (p.Fiber S)) qbar = (n : ℕ∞)) :
    ∃ g : S, g ∉ q.asIdeal ∧
      topologicalKrullDim (PrimeSpectrum (p.Fiber (Localization.Away g))) = (n : ℕ∞) := by
  obtain ⟨U, hqU, hU, hmin⟩ :=
    (CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt_isLeast qbar).1
  have hUdim : topologicalKrullDim U = (n : ℕ∞) := hmin.symm.trans hdim
  obtain ⟨g, hqD, hDU⟩ := exists_image_basicOpen_subset R S p qbar U hU hqU
  refine ⟨g, ?_, ?_⟩
  · intro hg
    apply hqD
    change g ∈ (PrimeSpectrum.comap (fiberMap R S p) qbar).asIdeal
    rw [hqbar]
    exact hg
  · have hle : topologicalKrullDim
        (PrimeSpectrum.basicOpen (fiberMap R S p g) : Set (PrimeSpectrum (p.Fiber S))) ≤
          (n : ℕ∞) := (subspace_dimension_mono hDU).trans hUdim.le
    have hge : (n : ℕ∞) ≤ topologicalKrullDim
        (PrimeSpectrum.basicOpen (fiberMap R S p g) : Set (PrimeSpectrum (p.Fiber S))) := by
      rw [← hdim]
      exact (CodexAIGC.Stacks.AffineModules.topologicalKrullDimAt_isLeast qbar).2
        ⟨(PrimeSpectrum.basicOpen (fiberMap R S p g) : Set (PrimeSpectrum (p.Fiber S))),
          hqD, (PrimeSpectrum.basicOpen _).isOpen, rfl⟩
    exact (IsHomeomorph.topologicalKrullDim_eq _
      (fiberLocalizationHomeomorph R S p g).isHomeomorph).trans (le_antisymm hle hge)

end CodexAIGC.Stacks.RelativeDimensionLocalization431

#print axioms CodexAIGC.Stacks.RelativeDimensionLocalization431.fiberMap
#print axioms CodexAIGC.Stacks.RelativeDimensionLocalization431.exists_fiberMap_eq_unit_smul
#print axioms CodexAIGC.Stacks.RelativeDimensionLocalization431.fiberLocalizationHomeomorph
#print axioms CodexAIGC.Stacks.RelativeDimensionLocalization431.exists_image_basicOpen_subset
#print axioms CodexAIGC.Stacks.RelativeDimensionLocalization431.exists_localization_fiber_dimension_eq
