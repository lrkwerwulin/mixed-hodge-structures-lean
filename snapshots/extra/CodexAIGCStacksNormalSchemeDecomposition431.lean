import CodexAIGCStacksNormalSchemeCore431
import CodexAIGCStacksNormalRingProductDecomposition431
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Constructions
import Mathlib.Topology.Irreducible

/-!
SPDX-License-Identifier: Apache-2.0

Actual fixed-c496 normal-scheme decomposition and connectedness proofs.
Original schemes, affine section rings, prime localizations, categorical
coproducts and scalar structures are retained. No decomposition, quotient
map, finite-component conclusion or desired irreducibility is an input.
Any finite-component, locally Noetherian or Noetherian premise below is the
one appearing in the corresponding original full mathematical statement.
No global domain, regularity or Serre condition is added.

This is an unfrozen source draft. Independent parent/source/API review and
actual native Lean/axiom checks remain pending. A source graph is not a
compiler dependency closure. This does not claim all057J/057K or Ch04.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On a normal scheme whose quasi-compact opens have finitely many irreducible components,
every point has an irreducible open neighbourhood. -/
private theorem exists_open_irreducible_nhds {X : Scheme.{u}}
    [IsNormal X]
    (hX : ∀ (U : X.Opens), IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := Γ(X, U)
  let eSpec := hU.isoSpec.hom.homeomorph
  have hfinSpec : (irreducibleComponents (PrimeSpectrum R)).Finite := by
    refine ((hX U hU.isCompact).image (eSpec '' ·)).subset fun Z hZ => ?_
    obtain ⟨z, hz⟩ := hZ.1.nonempty
    exact ⟨eSpec ⁻¹' Z, preimage_mem_irreducibleComponents hZ eSpec.isOpenEmbedding
      ⟨z, hz, eSpec.surjective z⟩, Set.image_preimage_eq Z eSpec.surjective⟩
  have : Finite (irreducibleComponents (PrimeSpectrum R)) := hfinSpec.to_subtype
  have : Finite (minimalPrimes R) := Finite.of_equiv (irreducibleComponents (PrimeSpectrum R))
    ((minimalPrimes.equivIrreducibleComponents R).toEquiv).symm
  have hnormalR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
    ((isNormal_tfae X).out 0 1).mp (inferInstance : IsNormal X) ⟨U, hU⟩
  obtain ⟨n, A, hComm, hDomain, hClosed, ⟨eRing⟩⟩ :=
    ((isIntegrallyClosed_tfae_of_finite_minimalPrimes (R := R) (Set.toFinite _)).out 0 2).mp
      hnormalR
  let : TopologicalSpace (Fin n) := ⊥
  let : DiscreteTopology (Fin n) := ⟨rfl⟩
  let eTop : PrimeSpectrum R ≃ₜ (Σ i, PrimeSpectrum (A i)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv eRing).trans
      (PrimeSpectrum.sigmaToPiHomeo A).symm
  let p := hU.primeIdealOf ⟨x, hxU⟩
  let i := (eTop p).1
  have : IsDomain (A i) := hDomain i
  let W : Set (PrimeSpectrum R) := eTop.symm '' (Sigma.fst ⁻¹' {i})
  have hWopen : IsOpen W := eTop.symm.isOpenMap _ (isOpen_sigma_fst_preimage _)
  have hSirred : IsIrreducible (Sigma.fst ⁻¹' {i} : Set (Σ j, PrimeSpectrum (A j))) := by
    rw [← Set.range_sigmaMk, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (A i))).image _
      continuous_sigmaMk.continuousOn
  have hWirred : IsIrreducible W := hSirred.image eTop.symm eTop.symm.continuous.continuousOn
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  exact ⟨hU.fromSpec.base '' W, hU.fromSpec.isOpenEmbedding.isOpenMap _ hWopen,
    ⟨p, ⟨eTop p, rfl, eTop.symm_apply_apply p⟩, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩,
    hWirred.image _ hU.fromSpec.isOpenEmbedding.continuous.continuousOn⟩

/-- Two irreducible components of a topological space that both meet one irreducible open set
are equal. An irreducible component meeting an open set is dense in its intersection with that
open set, so both components are contained in the irreducible component containing the open set,
and maximality forces equality. -/
theorem component_eq_of_open_irreducible_nhd {X : Type*} [TopologicalSpace X]
    (Z W : Set X) (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    (V : Set X) (hVopen : IsOpen V) (hVirr : IsIrreducible V)
    (hZV : (Z ∩ V).Nonempty) (hWV : (W ∩ V).Nonempty) : Z = W := by
  obtain ⟨C, hC, hVC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible V hVirr
  have aux (A : Set X) (hA : A ∈ irreducibleComponents X) (hAV : (A ∩ V).Nonempty) : A = C := by
    have hAdense : A ⊆ closure (A ∩ V) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hA.1.2 hVopen hAV
    have hAC : A ⊆ C := hAdense.trans (closure_minimal
      (Set.inter_subset_right.trans hVC) (isClosed_of_mem_irreducibleComponents C hC))
    exact Set.Subset.antisymm hAC (hA.2 hC.1 hAC)
  exact (aux Z hZ hZV).trans (aux W hW hWV).symm

/-- When every point has an irreducible open neighbourhood, irreducible components are open. -/
private theorem component_open_of_local_irreducible {X : Type*} [TopologicalSpace X]
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (hLocal : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V) : IsOpen Z := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hVopen, hxV, hVirr⟩ := hLocal x
  obtain ⟨C, hC, hVC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible V hVirr
  have hZeq : Z = C := component_eq_of_open_irreducible_nhd Z C hZ hC V hVopen hVirr
    ⟨x, hx, hxV⟩ ⟨x, hVC hxV, hxV⟩
  exact ⟨V, by simpa [hZeq] using hVC, hVopen, hxV⟩

/-- A scheme whose quasi-compact open subspaces have finitely many irreducible components is
normal if and only if it is isomorphic to a coproduct of normal integral schemes. -/
theorem isNormal_iff_exists_iso_coproduct
    {X : Scheme.{u}}
    (hX : ∀ (U : X.Opens), IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsNormal X ↔
      ∃ (ι : Type u) (Y : ι → Scheme.{u})
          (_ : ∀ i, IsNormal (Y i)) (_ : ∀ i, IsIntegral (Y i)),
        Nonempty (X ≅ ∐ Y) := by
  classical
  refine ⟨fun _ => ?_, fun ⟨_, Y, hnormalY, _, ⟨e⟩⟩ =>
    isNormal_of_openCover ((sigmaOpenCover Y).pushforwardIso e.inv) hnormalY⟩
  have hLocal := exists_open_irreducible_nhds hX
  have hOpen (C : irreducibleComponents X) : IsOpen (C : Set X) :=
    component_open_of_local_irreducible C C.property hLocal
  let Y : irreducibleComponents X → Scheme.{u} := fun C =>
    Scheme.Opens.toScheme (⟨(C : Set X), hOpen C⟩ : X.Opens)
  let α (C : irreducibleComponents X) : Y C ⟶ X :=
    Scheme.Opens.ι (⟨(C : Set X), hOpen C⟩ : X.Opens)
  have (C : irreducibleComponents X) : IsOpenImmersion (α C) := inferInstance
  have hcover : ⨆ C, (α C).opensRange = ⊤ := by
    apply top_unique
    intro x hx
    rw [Opens.mem_iSup]
    refine ⟨⟨irreducibleComponent x,
      irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
    change x ∈ (α ⟨irreducibleComponent x,
      irreducibleComponent_mem_irreducibleComponents x⟩).opensRange
    rw [Scheme.Hom.mem_opensRange]
    exact ⟨⟨x, mem_irreducibleComponent⟩, rfl⟩
  have hdisj : Pairwise (fun C D : irreducibleComponents X =>
      Disjoint (α C).opensRange (α D).opensRange) := by
    intro C D hCD
    apply disjoint_iff.mpr
    rw [Opens.ext_iff]
    apply Set.ext
    intro x
    simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hxC hxD
    obtain ⟨yC, rfl⟩ := Scheme.Hom.mem_opensRange.mp hxC
    obtain ⟨yD, heq⟩ := Scheme.Hom.mem_opensRange.mp hxD
    obtain ⟨V, hVopen, hxV, hVirr⟩ := hLocal (α C yC)
    have hCmem : α C yC ∈ (C : Set X) := yC.property
    have hDmem : α C yC ∈ (D : Set X) := by
      rw [← heq]
      exact yD.property
    exact hCD (Subtype.ext (component_eq_of_open_irreducible_nhd (C : Set X) (D : Set X)
      C.property D.property V hVopen hVirr ⟨α C yC, hCmem, hxV⟩ ⟨α C yC, hDmem, hxV⟩))
  have hcol : Nonempty (IsColimit (Cofan.mk X α)) :=
    nonempty_isColimit_cofanMk_of α hcover hdisj
  have hnormalY (C) : IsNormal (Y C) := isNormal_open (⟨(C : Set X), hOpen C⟩ : X.Opens)
  have hintegralY : ∀ C, IsIntegral (Y C) := by
    intro C
    have : IsNormal (Y C) := hnormalY C
    have : IrreducibleSpace (Y C) := by
      change IrreducibleSpace (↑(C : Set X))
      exact Subtype.irreducibleSpace C.property.1
    exact isIntegral_of_irreducibleSpace_of_isReduced (Y C)
  exact ⟨irreducibleComponents X, Y, hnormalY, hintegralY,
    ⟨(Classical.choice hcol).coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩

/-- A coproduct of normal schemes is normal. The summands form an open cover of the coproduct,
and normality is local on an open cover. -/
theorem isNormal_sigma {ι : Type u} [Small.{u} ι] (Y : ι → Scheme.{u})
    (hY : ∀ i, IsNormal (Y i)) : IsNormal (∐ Y) :=
  isNormal_of_openCover (sigmaOpenCover Y) hY

end AlgebraicGeometry

#print axioms AlgebraicGeometry.component_eq_of_open_irreducible_nhd
#print axioms AlgebraicGeometry.isNormal_iff_exists_iso_coproduct
#print axioms AlgebraicGeometry.isNormal_sigma
