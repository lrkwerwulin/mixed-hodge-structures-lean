import CodexAIGCStacksQuasiFiniteAffineSpace431
import CodexAIGCStacksFiniteOverSmoothResidueTransport431
import CodexAIGCStacksResidueFieldTranscendence431
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.Localization.Ideal

/-!
SPDX-License-Identifier: Apache-2.0

Mutable source-only actual ring residue-field clause of fixed-c496052E,
AffineFactorization.lean. The complete original public statement is retained,
including the original p/q, R compatibility, actual Q and the final letI map.
Only the existing431 relative-dimension name and selected source interfaces
are qualified. No residue-field algebra or scalar tower is added as input.

Native431 has no global Ideal.residueFieldAlgebra/isScalarTower_residueField
instance. Each needed field action is constructed from the actual native
Ideal.ResidueField.map; the initial R tower and the final change of base are
proved on those very maps. CO18 supplies the real standard polynomial prime,
its constant contraction and its purely transcendental residue field. The
compatible base-field ring equivalence is the actual localization residue map.

This is not frozen and does not assert pending parents independently reviewed.
It proves only the ring residue clause, not the later scheme factorization or
elementary neighbourhood existence. No Lean/native/scanner/Cache/CIM action.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial

namespace CodexAIGC.Stacks.QuasiFiniteAffineSpaceResidue431

/-- The same original prime extends to the principal localization and contracts
back to itself, because its powers are disjoint from the inverted element. -/
private theorem isPrime_map_away_and_comap_eq {R : Type*} [CommRing R]
    (p : Ideal R) [p.IsPrime] {a : R} (ha : a ∉ p) :
    (p.map (algebraMap R (Localization.Away a))).IsPrime ∧
      (p.map (algebraMap R (Localization.Away a))).comap
        (algebraMap R (Localization.Away a)) = p := by
  have h : Disjoint (Submonoid.powers a : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ h
    exact ha (Ideal.IsPrime.mem_of_pow_mem ‹_› j h)
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) _ p ‹_› h,
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) _ ‹_› h⟩

/-- Composition on actual residue-field maps, for the literal composite ring
homomorphism. No comparison of two chosen algebra structures is assumed. -/
private theorem residueField_map_comp {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B)
    (p : Ideal R) [p.IsPrime] (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (h₁ : p = P.comap f) (h₂ : P = Q.comap g) (h₃ : p = Q.comap (g.comp f)) :
    (Ideal.ResidueField.map P Q g h₂).comp (Ideal.ResidueField.map p P f h₁) =
      Ideal.ResidueField.map p Q (g.comp f) h₃ := by
  refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun r => ?_)
  simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]

/-- The actual map of canonical residue fields induced by the localization is
bijective; this is the native surjective-on-stalks residue theorem. -/
private theorem bijective_residueField_map_localizationAway
    {R : Type*} [CommRing R] (a : R) (p : Ideal R) [p.IsPrime]
    (P : Ideal (Localization.Away a)) [P.IsPrime]
    (h : p = P.comap (algebraMap R (Localization.Away a))) :
    Function.Bijective (Ideal.ResidueField.map p P
      (algebraMap R (Localization.Away a)) h) :=
  RingHom.SurjectiveOnStalks.residueFieldMap_bijective
    (RingHom.surjectiveOnStalks_of_isLocalization (Submonoid.powers a) _) p P h

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- Fixed052E's complete ring clause: an actual quasi-finite polynomial map on
the two original principal localizations, whose actual contracted prime has a
purely transcendental canonical residue extension over the original p. -/
theorem exists_quasiFinite_mvPolynomial_away_purelyTranscendental
    [Algebra.FiniteType R T] (p : Ideal R) [p.IsPrime]
    (q : Ideal T) [q.IsPrime] [q.LiesOver p]
    {n : ℕ} (hn : RelativeDimension431.relativeDimensionAt R q = n) :
    ∃ a ∉ p, ∃ b ∉ q,
      ∃ Φ : MvPolynomial (Fin n) (Localization.Away a) →+* Localization.Away b,
      ∃ Q : PrimeSpectrum (MvPolynomial (Fin n) (Localization.Away a)),
        Φ.comp (C.comp (algebraMap R (Localization.Away a))) =
            algebraMap R (Localization.Away b) ∧
          Φ.FiniteType ∧ Φ.QuasiFinite ∧
          Q.asIdeal = (q.map (algebraMap T (Localization.Away b))).comap Φ ∧
          ∃ hQp : p = Q.asIdeal.comap (C.comp (algebraMap R (Localization.Away a))),
            letI : Algebra p.ResidueField Q.asIdeal.ResidueField :=
              (Ideal.ResidueField.map p Q.asIdeal _ hQp).toAlgebra
            PurelyTranscendental p.ResidueField Q.asIdeal.ResidueField := by
  classical
  -- Install the actual original p-to-q residue map, rather than requiring a
  -- residue algebra or an R-compatible tower as an additional premise.
  letI : Algebra R q.ResidueField := inferInstance
  haveI : IsScalarTower R T q.ResidueField := inferInstance
  let pq : p.ResidueField →+* q.ResidueField :=
    Ideal.ResidueField.map p q (algebraMap R T) (Ideal.over_def q p)
  letI : Algebra p.ResidueField q.ResidueField := pq.toAlgebra
  haveI : IsScalarTower R p.ResidueField q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R q.ResidueField r =
        Ideal.ResidueField.map p q (algebraMap R T) (Ideal.over_def q p)
          (algebraMap R p.ResidueField r)
      rw [Ideal.ResidueField.map_algebraMap]
      exact IsScalarTower.algebraMap_apply R T q.ResidueField r
  obtain ⟨r, hr⟩ := ResidueFieldTranscendence431.exists_trdeg_residueField_eq_natCast p q
  obtain ⟨a, ha, b, hb, Φ, hcomm, hft, hqf, hcomap⟩ :=
    QuasiFiniteAffineSpace431.exists_quasiFinite_mvPolynomial_away_comap_map_eq p q hn hr
  obtain ⟨hPprime, hPp⟩ := isPrime_map_away_and_comap_eq p ha
  set A := Localization.Away a
  set P : Ideal A := p.map (algebraMap R A)
  letI : P.IsPrime := hPprime
  set s : Set (Fin n) := {i : Fin n | r ≤ (i : ℕ)}
  let J : Ideal (MvPolynomial (Fin n) A) := Ideal.map C P ⊔ Ideal.span (X '' s)
  have hJprime : J.IsPrime := Flatness.isPrime_sup_map_C_span_X P s
  letI : J.IsPrime := hJprime
  have hCP : J.comap (C : A →+* MvPolynomial (Fin n) A) = P :=
    Flatness.comap_C_sup_map_C_span_X P s
  have hQp : p = J.comap (C.comp (algebraMap R A)) := by
    rw [← Ideal.comap_comap, hCP, hPp]

  -- Canonical action of the localized base residue field on the actual J
  -- residue field, with exactly CO18's required constant compatibility.
  let PJ : P.ResidueField →+* J.ResidueField :=
    Ideal.ResidueField.map P J (C : A →+* MvPolynomial (Fin n) A) hCP.symm
  letI : Algebra P.ResidueField J.ResidueField := PJ.toAlgebra
  have hpt : PurelyTranscendental P.ResidueField J.ResidueField :=
    Flatness.purelyTranscendental_residueField_sup_map_C_span_X P s fun c => by
      change Ideal.ResidueField.map P J (C : A →+* MvPolynomial (Fin n) A) hCP.symm
          (algebraMap A P.ResidueField c) =
        algebraMap (MvPolynomial (Fin n) A) J.ResidueField (C c)
      exact Ideal.ResidueField.map_algebraMap P J C hCP.symm c

  let eA : p.ResidueField ≃+* P.ResidueField :=
    RingEquiv.ofBijective _ (bijective_residueField_map_localizationAway a p P hPp.symm)
  let instAlg : Algebra p.ResidueField J.ResidueField :=
    (Ideal.ResidueField.map p J (C.comp (algebraMap R A)) hQp).toAlgebra
  letI : Algebra p.ResidueField J.ResidueField := instAlg
  have hcompat : ∀ z : p.ResidueField,
      algebraMap p.ResidueField J.ResidueField z =
        algebraMap P.ResidueField J.ResidueField (eA z) := by
    intro z
    change Ideal.ResidueField.map p J (C.comp (algebraMap R A)) hQp z =
      Ideal.ResidueField.map P J (C : A →+* MvPolynomial (Fin n) A) hCP.symm
        (Ideal.ResidueField.map p P (algebraMap R A) hPp.symm z)
    exact (RingHom.congr_fun (residueField_map_comp (algebraMap R A)
      (C : A →+* MvPolynomial (Fin n) A) p P J hPp.symm hCP.symm hQp) z).symm
  have hptp : PurelyTranscendental p.ResidueField J.ResidueField :=
    Flatness.purelyTranscendental_of_ringEquiv_base eA hcompat hpt
  exact ⟨a, ha, b, hb, Φ, ⟨J, hJprime⟩,
    hcomm, hft, hqf, hcomap.symm, hQp, hptp⟩

end CodexAIGC.Stacks.QuasiFiniteAffineSpaceResidue431

#print axioms CodexAIGC.Stacks.QuasiFiniteAffineSpaceResidue431.exists_quasiFinite_mvPolynomial_away_purelyTranscendental
