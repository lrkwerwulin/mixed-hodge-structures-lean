import CodexAIGCStacksRelativeDimensionLocalization431
import CodexAIGCStacksRelativeDimensionNormalization431
import CodexAIGCStacksRelativeDimensionGeneratorLift431
import CodexAIGCStacksRelativeDimensionResidueFiber431
import CodexAIGCStacksRelativeDimensionSingleLocalization431
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
SPDX-License-Identifier: Apache-2.0

Unfrozen source-only candidate for the complete fixed-c496 Stacks00QE
assembler, QuasiFinite.lean (fixed blob e788bac), at the original p/qbar.
The primary's fibre-point `relativeDimensionAt R S p qbar` is expanded to its
literal infimum with the original IsOpen-then-membership index.  A private
two-inequality proof reindexes it to the already-existing native431 Stacks0055
point-local dimension on that same tensor fibre.  No new dimension definition,
canonical replacement point or contraction-equality premise is introduced.

The actual contraction of original q to R is proved from hqbar and native
fibre lying-over.  The localized ideal is exactly q.map, is proved prime and
is proved still to contract to the original p.  Normalization, lifting,
residue-field descent, genuine quasi-finite shrinking and the final single
localization are all constructed in the body from their actual producers.

This draft imports the selected mathematical source candidates, including
pending-review StageC4 and StepE1.  It is not a frozen source contract and
does not fabricate an independent review or a native result for those parents.
No Lean/scanner/Cache/controller/CIM/queue/native or main-state action occurs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TopologicalSpace

namespace CodexAIGC.Stacks.RelativeDimensionQuasiFinite431

/-- A real point of the original p-fibre contracts to p, so hqbar implies the
required contraction of the original q.  This is proved, not a new premise. -/
private theorem fiber_qR_eq_p
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (q : PrimeSpectrum S) (p : Ideal R) [p.IsPrime]
    (qbar : PrimeSpectrum (p.Fiber S))
    (hqbar : PrimeSpectrum.comap (RelativeDimensionLocalization431.fiberMap R S p) qbar = q) :
    q.asIdeal.under R = p := by
  letI : qbar.asIdeal.IsPrime := qbar.isPrime
  have hcomp : (RelativeDimensionLocalization431.fiberMap R S p).comp (algebraMap R S) =
      algebraMap R (p.Fiber S) :=
    (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).comp_algebraMap
  have hq : q.asIdeal = qbar.asIdeal.comap (RelativeDimensionLocalization431.fiberMap R S p) :=
    congrArg PrimeSpectrum.asIdeal hqbar.symm
  change q.asIdeal.comap (algebraMap R S) = p
  rw [hq, Ideal.comap_comap, hcomp]
  exact (qbar.asIdeal.over_def p).symm

/-- The primary's open-then-membership infimum equals existing0055's
membership-then-open infimum.  Only the two proof components are exchanged;
the actual open set, ambient space and original point are unchanged. -/
private theorem open_mem_iInf_eq_0055 {X : Type*} [TopologicalSpace X] (x : X) :
    (⨅ U : {U : Set X // IsOpen U ∧ x ∈ U}, topologicalKrullDim U.val) =
      AffineModules.topologicalKrullDimAt X x := by
  unfold AffineModules.topologicalKrullDimAt
  exact le_antisymm
    (le_iInf fun U => iInf_le_of_le ⟨U.1, U.2.2, U.2.1⟩ le_rfl)
    (le_iInf fun U => iInf_le_of_le ⟨U.1, U.2.2, U.2.1⟩ le_rfl)

/-- Complete Stacks00QE at the original specified p-fibre point: construct one
g of the original S outside q and a genuine R-compatible polynomial ring map
to literal S[1/g], of finite type and globally quasi-finite. -/
theorem quasiFinite_over_polynomial_of_relativeDimension
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (q : PrimeSpectrum S)
    (p : Ideal R) [hp : p.IsPrime]
    (qbar : PrimeSpectrum (p.Fiber S))
    (hqbar : PrimeSpectrum.comap (RelativeDimensionLocalization431.fiberMap R S p) qbar = q)
    (n : ℕ)
    (hdim : (⨅ U : {U : Set (PrimeSpectrum (p.Fiber S)) // IsOpen U ∧ qbar ∈ U},
      topologicalKrullDim U.val) = (n : ℕ∞)) :
    ∃ (g : S), g ∉ q.asIdeal ∧
      ∃ (φ : MvPolynomial (Fin n) R →+* Localization.Away g),
        φ.comp (algebraMap R (MvPolynomial (Fin n) R)) = algebraMap R (Localization.Away g) ∧
        φ.FiniteType ∧ φ.QuasiFinite := by
  classical
  have hdim0055 : AffineModules.topologicalKrullDimAt
      (PrimeSpectrum (p.Fiber S)) qbar = (n : ℕ∞) :=
    (open_mem_iInf_eq_0055 qbar).symm.trans hdim
  have hqp : q.asIdeal.under R = p := fiber_qR_eq_p R S q p qbar hqbar
  obtain ⟨g₁, hg1q, hg1dim⟩ :=
    RelativeDimensionLocalization431.exists_localization_fiber_dimension_eq
      R S q p qbar hqbar n hdim0055
  letI : Algebra.FiniteType R (Localization.Away g₁) := inferInstance
  obtain ⟨z, hzinj, hzfin⟩ :=
    RelativeDimensionNormalization431.exists_finite_injective_aeval_fiber_of_dimension
      R (Localization.Away g₁) p n hg1dim
  obtain ⟨y, c, hc, hy, hyinj, hyfin⟩ :=
    RelativeDimensionGeneratorLift431.exists_finite_injective_fiber_generator_lift
      R (Localization.Away g₁) p z hzinj hzfin

  -- The prime of this very same localization is the extension of original q.
  have hdisjoint : Disjoint (Submonoid.powers g₁ : Set S) (q.asIdeal : Set S) :=
    (Ideal.disjoint_powers_iff_notMem g₁ q.isPrime.isRadical).2 hg1q
  let q₁ : Ideal (Localization.Away g₁) :=
    q.asIdeal.map (algebraMap S (Localization.Away g₁))
  letI : q₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g₁) (Localization.Away g₁)
      q.asIdeal q.isPrime hdisjoint
  have hq1S : q₁.under S = q.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g₁) (Localization.Away g₁)
      q.isPrime hdisjoint
  haveI : IsScalarTower R S (Localization.Away g₁) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hq1R : q₁.under R = p := by
    calc
      q₁.under R = (q₁.under S).under R :=
        (Ideal.under_under (A := R) (B := S) q₁).symm
      _ = q.asIdeal.under R := congrArg (fun I : Ideal S => I.under R) hq1S
      _ = p := hqp

  -- The polynomial action is the actual evaluation at the lifted y, and its
  -- scalar tower/finite type are proved for the original R-action.
  let instB : Algebra (MvPolynomial (Fin n) R) (Localization.Away g₁) :=
    (MvPolynomial.aeval y).toRingHom.toAlgebra
  letI := instB
  haveI htower : IsScalarTower R (MvPolynomial (Fin n) R) (Localization.Away g₁) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    change algebraMap R (Localization.Away g₁) a =
      (MvPolynomial.aeval y) (algebraMap R (MvPolynomial (Fin n) R) a)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  letI : Algebra.FiniteType (MvPolynomial (Fin n) R) (Localization.Away g₁) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (MvPolynomial (Fin n) R)
      (Localization.Away g₁)
  have hfin : Module.Finite (q₁.under (MvPolynomial (Fin n) R)).ResidueField
      ((q₁.under (MvPolynomial (Fin n) R)).Fiber (Localization.Away g₁)) :=
    RelativeDimensionResidueFiber431.module_finite_residueField_fiber_of_finite_aeval
      R (Localization.Away g₁) p q₁ hq1R n y hyfin instB rfl
  obtain ⟨r, hr, hqf⟩ :=
    RelativeDimensionResidueFiber431.exists_quasiFinite_localization_of_finite_fiber
      (MvPolynomial (Fin n) R) (Localization.Away g₁) q₁ hfin
  exact RelativeDimensionSingleLocalization431.exists_g_phi
    R S q n g₁ hg1q instB htower r hr hqf

end CodexAIGC.Stacks.RelativeDimensionQuasiFinite431

#print axioms CodexAIGC.Stacks.RelativeDimensionQuasiFinite431.quasiFinite_over_polynomial_of_relativeDimension
