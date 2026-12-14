import CodexAIGCStacksRelativeDimensionQuasiFinite431
import CodexAIGCStacksRelativeDimensionCanonicalFiber431
import CodexAIGCStacksPrimeStandardForm431
import CodexAIGCStacksPolynomialSpecializationFiber431
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.RingHom.QuasiFinite
import Mathlib.RingTheory.RingHom.FiniteType

/-!
SPDX-License-Identifier: Apache-2.0

Source-only candidate for the complete fixed-c496 Stacks0520, at the original
p/q and the original compatible residue-field algebra.  The proof constructs
both actual principal localizations, the R-compatible finite-type/quasi-finite
map and the exact pulled-back prime ideal.  The existing431 relativeDimensionAt
definition is used; no new dimension definition or desired-result input is
introduced.  The canonical actual-fibre point is proved from the original q.

The first wrapper uses the complete original00QE source proof.  The residue
field of the same original localized prime is actually identified with that
of q; the kernel of the actual evaluation theta has the required transcendence
degree by a finite extension, before051P is invoked.  Coefficients are lifted
through one original base localization, and the last localization is of the
same original S.  Source/native approvals for imported candidates are tracked
externally; this file does not assert a native result or a chapter completion.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w x

open TopologicalSpace MvPolynomial
open scoped nonZeroDivisors
open CodexAIGC.Stacks.PolynomialSpecializationFiber431

namespace CodexAIGC.Stacks.QuasiFiniteAffineSpace431

/-- Complete00QE over the same canonical prime q, with the existing relative
dimension and an actual R-algebra map to an original-S principal localization. -/
theorem exists_quasiFinite_mvPolynomial_away {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] {n : ℕ}
    (hn : RelativeDimension431.relativeDimensionAt R q = (n : ℕ∞)) :
    ∃ g ∉ q, ∃ ψ : MvPolynomial (Fin n) R →ₐ[R] Localization.Away g,
      ψ.toRingHom.QuasiFinite := by
  let p : Ideal R := q.comap (algebraMap R S)
  let qbar := RelativeDimensionCanonicalFiber431.canonicalFiberPoint R S q
  have hdim0055 : AffineModules.topologicalKrullDimAt
      (PrimeSpectrum (p.Fiber S)) qbar = (n : ℕ∞) :=
    (RelativeDimensionCanonicalFiber431.relativeDimensionAt_eq_canonicalFiberPoint
      R S q).symm.trans hn
  have horder : (⨅ U : {U : Set (PrimeSpectrum (p.Fiber S)) // IsOpen U ∧ qbar ∈ U},
      topologicalKrullDim U.val) =
      AffineModules.topologicalKrullDimAt (PrimeSpectrum (p.Fiber S)) qbar := by
    unfold AffineModules.topologicalKrullDimAt
    exact le_antisymm
      (le_iInf fun U => iInf_le_of_le ⟨U.1, U.2.2, U.2.1⟩ le_rfl)
      (le_iInf fun U => iInf_le_of_le ⟨U.1, U.2.2, U.2.1⟩ le_rfl)
  obtain ⟨g, hg, φ, hcomm, _, hqf⟩ :=
    RelativeDimensionQuasiFinite431.quasiFinite_over_polynomial_of_relativeDimension
      R S ⟨q, ‹_›⟩ p qbar
      (RelativeDimensionCanonicalFiber431.canonicalFiberPoint_comap R S q)
      n (horder.trans hdim0055)
  exact ⟨g, hg, AlgHom.mk φ (DFunLike.congr_fun hcomm), hqf⟩

private lemma eq_zero_of_C_mem_span_X_image {σ K : Type*} [CommRing K] {s : Set σ} {c : K}
    (h : C c ∈ Ideal.span (X '' s : Set (MvPolynomial σ K))) : c = 0 := by
  classical
  by_contra hc
  rw [mem_ideal_span_X_image] at h
  obtain ⟨i, -, hi⟩ := h 0 (by simpa [mem_support_iff] using hc)
  exact hi rfl

/-- Every element of `κ(𝔭)` becomes the image of an element of `R` after multiplication by the
image of an element of `R` outside `𝔭`. -/
private lemma exists_algebraMap_mul_mem_range {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    (c : p.ResidueField) :
    ∃ b, algebraMap R p.ResidueField b ≠ 0 ∧
      algebraMap R p.ResidueField b * c ∈ (algebraMap R p.ResidueField).range := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ p)) c
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (b : R ⧸ p)
  have hb : algebraMap R p.ResidueField b' = algebraMap (R ⧸ p) p.ResidueField b := by
    rw [IsScalarTower.algebraMap_apply R (R ⧸ p) p.ResidueField, Ideal.Quotient.algebraMap_eq,
      hb']
  refine ⟨b', ?_, a', ?_⟩
  · rw [hb]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  · rw [hb, mul_comm, hab, IsScalarTower.algebraMap_apply R (R ⧸ p) p.ResidueField,
      Ideal.Quotient.algebraMap_eq]

/-- Let `T` be quasi-finite over `B`, let `Q` be a prime of `T`, and let
`θ : k[σ] → κ(Q)` be a `k`-algebra map from a polynomial ring over a field whose composite with a
ring map `B → k[σ]` is the canonical map `B → κ(Q)`. Then the residue field of the prime
`ker θ` has the same transcendence degree over `k` as `κ(Q)`: indeed `κ(Q)` is finite over
`κ(ker θ)`, because it is quasi-finite over `B`. -/
private lemma lift_trdeg_residueField_ker_eq {k : Type u} {B : Type w} {T : Type v}
    {σ : Type x} [Field k] [CommRing B] [CommRing T] [Algebra B T] [Algebra.QuasiFinite B T]
    (Q : Ideal T) [Q.IsPrime] [Algebra k Q.ResidueField]
    (θ : MvPolynomial σ k →ₐ[k] Q.ResidueField) (π : B →+* MvPolynomial σ k)
    (hθπ : θ.toRingHom.comp π = algebraMap B Q.ResidueField)
    (qbar : Ideal (MvPolynomial σ k)) [qbar.IsPrime] (hqbar : RingHom.ker θ.toRingHom = qbar) :
    Cardinal.lift.{v} (Algebra.trdeg k qbar.ResidueField) =
      Cardinal.lift.{max u x} (Algebra.trdeg k Q.ResidueField) := by
  set L := Q.ResidueField
  have hunit : qbar.primeCompl ≤ (IsUnit.submonoid L).comap θ.toRingHom := fun x hx =>
    isUnit_iff_ne_zero.mpr fun h => hx (hqbar ▸ RingHom.mem_ker.mpr h)
  let ι : qbar.ResidueField →+* L := Ideal.ResidueField.lift qbar θ.toRingHom hqbar.ge hunit
  let : Algebra qbar.ResidueField L := ι.toAlgebra
  have : IsScalarTower k qbar.ResidueField L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k L c = ι (algebraMap k qbar.ResidueField c)
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) qbar.ResidueField,
      Ideal.ResidueField.lift_algebraMap]
    exact (θ.commutes c).symm
  let : Algebra B qbar.ResidueField :=
    ((algebraMap (MvPolynomial σ k) qbar.ResidueField).comp π).toAlgebra
  have : IsScalarTower B qbar.ResidueField L := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap B L x = ι (algebraMap (MvPolynomial σ k) qbar.ResidueField (π x))
    rw [Ideal.ResidueField.lift_algebraMap]
    exact (DFunLike.congr_fun hθπ x).symm
  have : Algebra.QuasiFinite qbar.ResidueField L := .of_restrictScalars B _ _
  have : Module.Finite qbar.ResidueField L := .of_quasiFinite
  have : FaithfulSMul k qbar.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  have : FaithfulSMul qbar.ResidueField L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ι.injective
  have hadd := lift_trdeg_add_eq k qbar.ResidueField L
  rwa [trdeg_eq_zero (R := qbar.ResidueField) (A := L), Cardinal.lift_zero, add_zero] at hadd

theorem exists_quasiFinite_mvPolynomial_away_comap_map_eq
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra p.ResidueField q.ResidueField] [IsScalarTower R p.ResidueField q.ResidueField]
    {n r : ℕ} (hn : RelativeDimension431.relativeDimensionAt R q = n)
    (hr : Algebra.trdeg p.ResidueField q.ResidueField = r) :
    ∃ f ∉ p, ∃ g ∉ q, ∃ φ : MvPolynomial (Fin n) (Localization.Away f) →+* Localization.Away g,
      φ.comp (C.comp (algebraMap R (Localization.Away f))) =
        algebraMap R (Localization.Away g) ∧
      φ.FiniteType ∧ φ.QuasiFinite ∧
      (q.map (algebraMap S (Localization.Away g))).comap φ =
        Ideal.map C (p.map (algebraMap R (Localization.Away f))) ⊔
          Ideal.span (X '' {i : Fin n | r ≤ (i : ℕ)}) := by
  classical
  -- Step 1: a quasi-finite map `ψ : R[t] → S_{g₀}` (Stacks 00QE).
  obtain ⟨g₀, hg₀, ψ, hψ⟩ := exists_quasiFinite_mvPolynomial_away q hn
  set T := Localization.Away g₀
  have hpow : ∀ j, g₀ ^ j ∉ q := fun j h => hg₀ (Ideal.IsPrime.mem_of_pow_mem ‹_› j h)
  have hdisj : Disjoint (Submonoid.powers g₀ : Set S) q :=
    Set.disjoint_left.mpr fun _ ⟨j, hj⟩ => hj ▸ hpow j
  set Q₀ := q.map (algebraMap S T)
  have hQ₀ : Q₀.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g₀) T q ‹_› hdisj
  have hQ₀q : Q₀.comap (algebraMap S T) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g₀) T ‹_› hdisj
  set k := p.ResidueField
  set L := Q₀.ResidueField
  set resT := algebraMap T L
  have hresT : ∀ x, resT x = 0 ↔ x ∈ Q₀ := fun x => Ideal.algebraMap_residueField_eq_zero
  set eSL : q.ResidueField →+* L := Ideal.ResidueField.map q Q₀ (algebraMap S T) hQ₀q.symm
  let : Algebra k L := (eSL.comp (algebraMap k q.ResidueField)).toAlgebra
  have hkL : ∀ a : R, algebraMap k L (algebraMap R k a) =
      resT (algebraMap S T (algebraMap R S a)) := by
    intro a
    change eSL (algebraMap k q.ResidueField (algebraMap R k a)) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S q.ResidueField,
      Ideal.ResidueField.map_algebraMap]
  have htrL : Algebra.trdeg k L = r := by
    let e : q.ResidueField ≃ₐ[k] L := AlgEquiv.ofBijective
      { eSL with commutes' := fun _ => rfl }
      (RingHom.SurjectiveOnStalks.residueFieldMap_bijective
        (RingHom.surjectiveOnStalks_of_isLocalization (Submonoid.powers g₀) T) q Q₀ hQ₀q.symm)
    rw [← e.trdeg_eq, hr]
  -- Step 2: the prime `𝔮̄'` of `κ(𝔭)[t]` corresponding to `𝔮' = ψ⁻¹(𝔮S_{g₀})`.
  let θ : MvPolynomial (Fin n) k →ₐ[k] L := aeval fun i => resT (ψ (X i))
  have hθπ : θ.toRingHom.comp (map (algebraMap R k)) = resT.comp ψ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [θ, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_C, hkL]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply R S T]
    · simp [θ]
  set qbar := RingHom.ker θ.toRingHom
  have : qbar.IsPrime := RingHom.ker_isPrime _
  have hq' : Q₀.comap ψ.toRingHom = qbar.comap (map (algebraMap R k)) := by
    rw [RingHom.comap_ker, hθπ, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
  have htr : Algebra.trdeg k qbar.ResidueField = r := by
    let : Algebra (MvPolynomial (Fin n) R) T := ψ.toRingHom.toAlgebra
    have : Algebra.QuasiFinite (MvPolynomial (Fin n) R) T := hψ
    have hadd := lift_trdeg_residueField_ker_eq Q₀ θ (map (algebraMap R k))
      (hθπ.trans (IsScalarTower.algebraMap_eq _ T L).symm) qbar rfl
    rw [htrL, Cardinal.lift_natCast] at hadd
    exact Cardinal.lift_eq_nat_iff.mp hadd
  -- Step 3: Noether normalization adapted to `𝔮̄'` (Stacks 051P).
  obtain ⟨φb, hφb, hφbq⟩ := CodexAIGC.Stacks.PrimeStandardForm431.exists_finite_comap_eq_span_X_image_of_trdeg_eq qbar htr
  -- Step 4: lift the images of the variables to `R_f[t]`.
  obtain ⟨f, hf0, hH⟩ := exists_C_mul_mem_range_map (algebraMap R k)
    (exists_algebraMap_mul_mem_range p) (Finset.univ.image fun i => φb (X i))
  choose! H hH using hH
  have hfp : f ∉ p := fun h => hf0 (Ideal.algebraMap_residueField_eq_zero.mpr h)
  set A := Localization.Away f
  have hfu : IsUnit (algebraMap R k f) := isUnit_iff_ne_zero.mpr hf0
  let ρ : A →+* k := IsLocalization.Away.lift f hfu
  have hρR : ρ.comp (algebraMap R A) = algebraMap R k := IsLocalization.Away.lift_comp f hfu
  have hρR' : ∀ a, ρ (algebraMap R A a) = algebraMap R k a := IsLocalization.Away.lift_eq f hfu
  have hρ : ∀ c : k, ∃ b, ρ b ≠ 0 ∧ ρ b * c ∈ ρ.range := by
    intro c
    obtain ⟨b, hb, a, ha⟩ := exists_algebraMap_mul_mem_range p c
    exact ⟨algebraMap R A b, by rwa [hρR'], algebraMap R A a, by rw [hρR', hρR', ha]⟩
  let h : Fin n → MvPolynomial (Fin n) A := fun i =>
    C (IsLocalization.Away.invSelf f) * map (algebraMap R A) (H (φb (X i)))
  have hh : ∀ i, map ρ (h i) = φb (X i) := by
    intro i
    have hinv : ρ (IsLocalization.Away.invSelf f) * algebraMap R k f = 1 := by
      rw [← hρR', ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    simp only [h, map_mul, map_C, map_map, hρR]
    rw [hH _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ← mul_assoc, ← C_mul, hinv, C_1,
      one_mul]
  let Φ : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin n) A := aeval h
  have hcomm : (map ρ).comp Φ.toRingHom = φb.toRingHom.comp (map ρ) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, map_C,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · simp [Φ, hh]
  -- Step 5: the prime `𝔮'R_f[t]` and the prime below it.
  set 𝔔 := qbar.comap (map ρ : MvPolynomial (Fin n) A →+* _)
  have h𝔔 : 𝔔.IsPrime := Ideal.comap_isPrime _ _
  have h𝔔x : 𝔔.comap Φ.toRingHom =
      (Ideal.span (X '' {i : Fin n | r ≤ (i : ℕ)})).comap (map ρ) := by
    rw [Ideal.comap_comap, hcomm, ← Ideal.comap_comap]
    exact congrArg (Ideal.comap _) hφbq
  have hkerρ : RingHom.ker ρ = p.map (algebraMap R A) := by
    have : (RingHom.ker ρ).comap (algebraMap R A) = p := by
      rw [RingHom.comap_ker, hρR, Ideal.ker_algebraMap_residueField]
    exact (IsLocalization.map_under (Submonoid.powers f) A _).symm.trans (congrArg _ this)
  have hC : (𝔔.comap Φ.toRingHom).comap C = RingHom.ker ρ := by
    ext a
    rw [h𝔔x, Ideal.mem_comap, Ideal.mem_comap, map_C, RingHom.mem_ker]
    exact ⟨eq_zero_of_C_mem_span_X_image, fun h0 => by simp [h0]⟩
  -- Step 6: quasi-finiteness of `R_f[x] → R_f[t]_G` (Stacks 00QA).
  obtain ⟨G, hG, hGqf⟩ := exists_notMem_quasiFinite_away ρ hρ Φ φb hφb hcomm 𝔔 hC
  -- Step 7: clear the denominators of `G`, and find the element of `S` to invert.
  obtain ⟨⟨b, hb⟩, hbG⟩ := IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers f)
    G.coeffs
  obtain ⟨G₀, hG₀⟩ := exists_map_eq_C_mul (algebraMap R A) (algebraMap R A b) G fun m hm => by
    obtain ⟨x, hx⟩ := hbG _ (coeff_mem_coeffs m hm)
    exact ⟨x, by rw [hx, Algebra.smul_def]⟩
  obtain ⟨⟨s, _, j, rfl⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g₀) (ψ G₀)
  simp only at hs
  have hbk : algebraMap R k b ≠ 0 := by
    obtain ⟨m, rfl⟩ := hb
    rw [map_pow]
    exact pow_ne_zero _ hf0
  have hsq : s ∉ q := by
    intro hsq
    have h1 : ψ G₀ * algebraMap S T (g₀ ^ j) ∈ Q₀ := hs ▸ Ideal.mem_map_of_mem _ hsq
    have h2 : algebraMap S T (g₀ ^ j) ∉ Q₀ := by
      rw [← Ideal.mem_comap, hQ₀q]
      exact hpow j
    have h3 : G₀ ∈ Q₀.comap ψ.toRingHom := (hQ₀.mem_or_mem h1).resolve_right h2
    rw [hq', Ideal.mem_comap, ← hρR, ← map_map, hG₀] at h3
    change C (algebraMap R A b) * G ∈ 𝔔 at h3
    rcases h𝔔.mem_or_mem h3 with h4 | h4
    · rw [Ideal.mem_comap, map_C, RingHom.mem_ker, hρR'] at h4
      change θ (C _) = 0 at h4
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes] at h4
      exact hbk ((algebraMap k L).injective (h4.trans (map_zero _).symm))
    · exact hG h4
  set g := g₀ * (algebraMap R S f * s)
  have hgq : g ∉ q := by
    have hfq : algebraMap R S f ∉ q := by
      rwa [← Ideal.mem_comap, ← Ideal.under_def, ← q.over_def p]
    exact Ideal.IsPrime.mul_notMem ‹_› hg₀ (Ideal.IsPrime.mul_notMem ‹_› hfq hsq)
  set Sg := Localization.Away g
  have hgu : IsUnit (algebraMap S Sg g) := IsLocalization.Away.algebraMap_isUnit g
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hgu
  obtain ⟨hg₀u, hfS, hsu⟩ := hgu
  have hfu' : IsUnit (algebraMap R Sg f) := by rwa [IsScalarTower.algebraMap_apply R S Sg]
  -- Step 8: the map `φ`.
  let τ : T →+* Sg := IsLocalization.Away.lift g₀ hg₀u
  have hτ : τ.comp (algebraMap S T) = algebraMap S Sg := IsLocalization.Away.lift_comp g₀ hg₀u
  let α : A →+* Sg := IsLocalization.Away.lift f hfu'
  have hα : ∀ a, α (algebraMap R A a) = algebraMap R Sg a := IsLocalization.Away.lift_eq f hfu'
  let γ : MvPolynomial (Fin n) A →+* Sg := eval₂Hom α fun i => τ (ψ (X i))
  have hγψ : γ.comp (map (algebraMap R A)) = τ.comp ψ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [γ, RingHom.comp_apply, map_C, eval₂Hom_C, hα, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply R S T,
        ← RingHom.comp_apply τ, hτ, ← IsScalarTower.algebraMap_apply]
    · simp [γ]
  have hRalg : (γ.comp Φ.toRingHom).comp (C.comp (algebraMap R A)) = algebraMap R Sg := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    simp only [γ, eval₂Hom_C]
    exact hα a
  refine ⟨f, hfp, g, hgq, γ.comp Φ.toRingHom, hRalg, ?_, ?_, ?_⟩
  · -- finite type
    refine RingHom.FiniteType.of_comp_finiteType (f := C.comp (algebraMap R A)) ?_
    rw [hRalg, IsScalarTower.algebraMap_eq R S Sg]
    exact (RingHom.finiteType_holdsForLocalizationAway Sg g).comp
      (RingHom.finiteType_algebraMap.mpr ‹_›)
  · -- quasi-finite
    have hγG : IsUnit (γ G) := by
      have h1 : γ (map (algebraMap R A) G₀) = τ (ψ G₀) := DFunLike.congr_fun hγψ G₀
      have h2 : IsUnit (τ (ψ G₀)) := by
        have : τ (ψ G₀) * τ (algebraMap S T (g₀ ^ j)) = algebraMap S Sg s := by
          rw [← map_mul, hs, ← RingHom.comp_apply, hτ]
        exact isUnit_of_mul_isUnit_left (this ▸ hsu)
      rw [← h1, hG₀, map_mul] at h2
      exact isUnit_of_mul_isUnit_right h2
    let δ : Localization.Away G →+* Sg := IsLocalization.Away.lift G hγG
    have hδ : δ.comp (algebraMap (MvPolynomial (Fin n) A) (Localization.Away G)) = γ :=
      IsLocalization.Away.lift_comp G hγG
    have hτqf : τ.QuasiFinite := by
      refine RingHom.QuasiFinite.of_comp (g := algebraMap S T) ?_
      rw [hτ]
      exact RingHom.QuasiFinite.holdsForLocalizationAway Sg g
    have hδqf : δ.QuasiFinite := by
      refine RingHom.QuasiFinite.of_comp
        (g := (algebraMap (MvPolynomial (Fin n) A) (Localization.Away G)).comp
          (map (algebraMap R A))) ?_
      rw [← RingHom.comp_assoc, hδ, hγψ]
      exact hτqf.comp hψ
    rw [← hδ, RingHom.comp_assoc]
    exact hδqf.comp hGqf
  · -- the preimage of `𝔮S_g`
    have hχu : IsUnit (resT (algebraMap S T g)) := by
      rwa [isUnit_iff_ne_zero, Ne, hresT, ← Ideal.mem_comap, hQ₀q]
    let χ : Sg →+* L := IsLocalization.Away.lift (g := resT.comp (algebraMap S T)) g hχu
    have hχS : χ.comp (algebraMap S Sg) = resT.comp (algebraMap S T) :=
      IsLocalization.Away.lift_comp g hχu
    have hkerχ : RingHom.ker χ = q.map (algebraMap S Sg) := by
      have : (RingHom.ker χ).comap (algebraMap S Sg) = q := by
        rw [RingHom.comap_ker, hχS, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField, hQ₀q]
      exact (IsLocalization.map_under (Submonoid.powers g) Sg _).symm.trans (congrArg _ this)
    have hχτ : χ.comp τ = resT := IsLocalization.ringHom_ext (Submonoid.powers g₀)
      (by rw [RingHom.comp_assoc, hτ, hχS])
    have hχα : χ.comp α = (algebraMap k L).comp ρ := by
      refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a => ?_)
      simp only [RingHom.comp_apply, hα, hρR']
      rw [hkL, IsScalarTower.algebraMap_apply R S Sg, ← RingHom.comp_apply χ, hχS,
        RingHom.comp_apply]
    have hχγ : χ.comp γ = θ.toRingHom.comp (map ρ) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, γ, eval₂Hom_C, map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact DFunLike.congr_fun hχα a
      · simp only [RingHom.comp_apply, γ, eval₂Hom_X', map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, θ, aeval_X]
        exact DFunLike.congr_fun hχτ _
    rw [← hkerχ, RingHom.comap_ker, ← RingHom.comp_assoc, hχγ, RingHom.comp_assoc, hcomm,
      ← RingHom.comp_assoc, ← RingHom.comap_ker, ← RingHom.comap_ker]
    change (qbar.comap φb.toRingHom).comap (map ρ) = _
    rw [show qbar.comap φb.toRingHom = _ from hφbq, comap_coefficientMap_span_variables, hkerρ]

end CodexAIGC.Stacks.QuasiFiniteAffineSpace431

#print axioms CodexAIGC.Stacks.QuasiFiniteAffineSpace431.exists_quasiFinite_mvPolynomial_away
#print axioms CodexAIGC.Stacks.QuasiFiniteAffineSpace431.exists_quasiFinite_mvPolynomial_away_comap_map_eq
