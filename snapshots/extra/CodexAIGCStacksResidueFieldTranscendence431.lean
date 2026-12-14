import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Basic

/-!
SPDX-License-Identifier: Apache-2.0

Source-only candidate for the exact fixed-c496 ResidueFieldTrdeg inputs of052E.
Native431 has no FieldTheory.FinTrdeg module.  No new FinTrdeg definition or
assumed finiteness is used here: take the actual finite-type subalgebra
provided by EssFiniteType, use its actual localization to prove algebraicity,
then use the native transcendence-degree tower formula and finite-type bound.
Both original residue-field conclusions retain their original full hypotheses.
Source review, freezing and new Lean/kernel acceptance are still pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.Stacks.ResidueFieldTranscendence431

/-- A field extension essentially of finite type has finite transcendence
degree.  The finite-type subalgebra and localization come from the actual
EssFiniteType structure, without a finite-type-as-a-ring premise on L. -/
theorem trdeg_lt_aleph0_of_essFiniteType
    (k L : Type*) [Field k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L] :
    Algebra.trdeg k L < Cardinal.aleph0 := by
  let A := Algebra.EssFiniteType.subalgebra k L
  let M := Algebra.EssFiniteType.submonoid k L
  haveI : Algebra.FiniteType k A := inferInstance
  haveI : IsLocalization M L := inferInstance
  haveI : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L M
  haveI : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  haveI : FaithfulSMul A L :=
    (faithfulSMul_iff_algebraMap_injective A L).mpr
      (show Function.Injective (algebraMap A L) from Subtype.val_injective)
  have h := trdeg_add_eq k A L
  rw [trdeg_eq_zero (R := A) (A := L), add_zero] at h
  rw [← h]
  exact trdeg_lt_aleph0 k A

/-- The original residue field is essentially of finite type over R. -/
theorem essFiniteType_residueField_of_finiteType
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [Algebra.FiniteType R T]
    (q : Ideal T) [q.IsPrime] :
    Algebra.EssFiniteType R q.ResidueField :=
  Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom R (Localization.AtPrime q) q.ResidueField)
    IsLocalRing.residue_surjective

/-- The original numerical input of052E: for the same primes p/q with any
specified R-compatible residue-field algebra, the actual trdeg is a natural. -/
theorem exists_trdeg_residueField_eq_natCast
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [Algebra.FiniteType R T]
    (p : Ideal R) [p.IsPrime] (q : Ideal T) [q.IsPrime]
    [Algebra p.ResidueField q.ResidueField] [IsScalarTower R p.ResidueField q.ResidueField] :
    ∃ r : ℕ, Algebra.trdeg p.ResidueField q.ResidueField = r := by
  letI : Algebra.EssFiniteType R q.ResidueField :=
    essFiniteType_residueField_of_finiteType q
  letI : Algebra.EssFiniteType p.ResidueField q.ResidueField :=
    Algebra.EssFiniteType.of_comp R p.ResidueField q.ResidueField
  exact Cardinal.lt_aleph0.mp
    (trdeg_lt_aleph0_of_essFiniteType p.ResidueField q.ResidueField)

end CodexAIGC.Stacks.ResidueFieldTranscendence431

#print axioms CodexAIGC.Stacks.ResidueFieldTranscendence431.trdeg_lt_aleph0_of_essFiniteType
#print axioms CodexAIGC.Stacks.ResidueFieldTranscendence431.essFiniteType_residueField_of_finiteType
#print axioms CodexAIGC.Stacks.ResidueFieldTranscendence431.exists_trdeg_residueField_eq_natCast
