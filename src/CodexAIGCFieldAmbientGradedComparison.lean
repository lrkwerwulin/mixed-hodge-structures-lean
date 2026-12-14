import CodexAIGCFieldComplexification
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FieldAmbientGraded
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra K ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The complex-linear image of `ℂ ⊗ Q` in `ℂ ⊗ P`, using the relative subspace. -/
abbrev complexExtendedDenominator (P Q : Submodule K V) :
    Submodule ℂ (ℂ ⊗[K] P) :=
  LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ
    ((relativeSubspace P Q).subtype.restrictScalars K))

/-- Extension of scalars commutes with the genuine subspace quotient.
The comparison is complex-linear, including multiplication on the left tensor factor. -/
def complexGradedQuotientEquiv (P Q : Submodule K V) :
    (ℂ ⊗[K] GradedQuotient P Q) ≃ₗ[ℂ]
      ((ℂ ⊗[K] P) ⧸ complexExtendedDenominator P Q) :=
  TensorProduct.AlgebraTensorModule.tensorQuotientEquiv ℂ K ℂ
    (relativeSubspace P Q)

@[simp] theorem complexGradedQuotientEquiv_tmul (P Q : Submodule K V)
    (z : ℂ) (x : P) :
    complexGradedQuotientEquiv P Q (z ⊗ₜ[K] gradedClass P Q x) =
      (complexExtendedDenominator P Q).mkQ (z ⊗ₜ[K] x) := rfl

@[simp] theorem complexGradedQuotientEquiv_symm_tmul (P Q : Submodule K V)
    (z : ℂ) (x : P) :
    (complexGradedQuotientEquiv P Q).symm
      ((complexExtendedDenominator P Q).mkQ (z ⊗ₜ[K] x)) =
      z ⊗ₜ[K] gradedClass P Q x := rfl

end CodexAIGC.MixedHodge.FieldAmbientGraded

namespace CodexAIGC.MixedHodge.FieldAmbientGraded
open scoped TensorProduct
variable {K : Type*} [Field K] [Algebra K ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Canonical complex-linear projection onto the complexified rational graded piece. -/
def complexGradedProjection (P Q : Submodule K V) :
    (ℂ ⊗[K] P) →ₗ[ℂ] (ℂ ⊗[K] GradedQuotient P Q) :=
  (complexGradedQuotientEquiv P Q).symm.toLinearMap.comp
    (complexExtendedDenominator P Q).mkQ

@[simp] theorem complexGradedProjection_tmul (P Q : Submodule K V)
    (z : ℂ) (x : P) :
    complexGradedProjection P Q (z ⊗ₜ[K] x) =
      z ⊗ₜ[K] gradedClass P Q x := rfl

theorem complexGradedProjection_surjective (P Q : Submodule K V) :
    Function.Surjective (complexGradedProjection P Q) :=
  (complexGradedQuotientEquiv P Q).symm.surjective.comp
    (Submodule.mkQ_surjective (complexExtendedDenominator P Q))

/-- This projection is exactly extension of scalars of the rational quotient projection. -/
theorem complexGradedProjection_eq_baseChange (P Q : Submodule K V) :
    complexGradedProjection P Q = (gradedClass P Q).baseChange ℂ := by
  ext
  rfl

end CodexAIGC.MixedHodge.FieldAmbientGraded


namespace CodexAIGC.MixedHodge.FieldAmbientGraded
open scoped TensorProduct
variable {K : Type*} [Field K] [Algebra K ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- In the ambient complexification, the relative denominator has exactly the image `Q_C`. -/
theorem complexExtendedDenominator_ambient_image (P Q : Submodule K V) (hQP : Q ≤ P) :
    (complexExtendedDenominator P Q).map (P.subtype.baseChange ℂ) = Q.baseChange ℂ := by
  change ((relativeSubspace P Q).baseChange ℂ).map (P.subtype.baseChange ℂ) = _
  rw [← FieldComplexification.baseChange_map]
  congr 1
  exact (Submodule.map_comap_subtype P Q).trans (inf_eq_right.mpr hQP)

/-- The canonical flat scalar-extension equivalence identifies the two denominators. -/
theorem complexExtendedDenominator_toBaseChange (P Q : Submodule K V) (hQP : Q ≤ P) :
    (complexExtendedDenominator P Q).map
      (Submodule.toBaseChange.toLinearEquiv ℂ P).toLinearMap =
      relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ) := by
  apply Submodule.map_injective_of_injective (P.baseChange ℂ).injective_subtype
  rw [← Submodule.map_comp]
  change (complexExtendedDenominator P Q).map (P.subtype.baseChange ℂ) =
    ((Q.baseChange ℂ).comap (P.baseChange ℂ).subtype).map (P.baseChange ℂ).subtype
  rw [complexExtendedDenominator_ambient_image P Q hQP, Submodule.map_comap_subtype]
  exact (inf_eq_right.mpr (Submodule.baseChange_mono ℂ hQP)).symm

/-- The actual ambient quotient `P_C / Q_C` is complex-linearly equivalent to `ℂ ⊗ (P/Q)`. -/
def ambientGradedComparison (P Q : Submodule K V) (hQP : Q ≤ P) :
    GradedQuotient (P.baseChange ℂ) (Q.baseChange ℂ) ≃ₗ[ℂ]
      FieldComplexification.Carrier (K:=K) (GradedQuotient P Q) :=
  (Submodule.Quotient.equiv (complexExtendedDenominator P Q)
    (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ))
    (Submodule.toBaseChange.toLinearEquiv ℂ P)
    (complexExtendedDenominator_toBaseChange P Q hQP)).symm.trans
      (complexGradedQuotientEquiv P Q).symm

/-- Compatibility with the two quotient projections under the canonical numerator equivalence. -/
@[simp] theorem ambientGradedComparison_class (P Q : Submodule K V) (hQP : Q ≤ P)
    (x : ℂ ⊗[K] P) :
    ambientGradedComparison P Q hQP
      (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
        (Submodule.toBaseChange.toLinearEquiv ℂ P x)) =
      complexGradedProjection P Q x := by
  let e := Submodule.Quotient.equiv (complexExtendedDenominator P Q)
    (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ))
    (Submodule.toBaseChange.toLinearEquiv ℂ P)
    (complexExtendedDenominator_toBaseChange P Q hQP)
  change (complexGradedQuotientEquiv P Q).symm
    (e.symm (e ((complexExtendedDenominator P Q).mkQ x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

@[simp] theorem ambientGradedComparison_tmul_class (P Q : Submodule K V) (hQP : Q ≤ P)
    (z : ℂ) (x : P) :
    ambientGradedComparison P Q hQP
      (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
        (Submodule.toBaseChange.toLinearEquiv ℂ P (z ⊗ₜ[K] x))) =
      z ⊗ₜ[K] gradedClass P Q x := by
  rw [ambientGradedComparison_class, complexGradedProjection_tmul]

end CodexAIGC.MixedHodge.FieldAmbientGraded


namespace CodexAIGC.MixedHodge.FieldAmbientGraded
open scoped TensorProduct
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Canonical conjugation preserves every scalar-extended rational subspace. -/
theorem conjugate_mem_baseChange (P : Submodule K V) (x : Carrier (K:=K) V)
    (hx : x ∈ P.baseChange ℂ) : conj x ∈ P.baseChange ℂ :=
  (mem_conjSubmodule (P.baseChange ℂ) x).mp (by simpa using hx)

/-- The ambient conjugation restricted to the actual numerator subspace. -/
def ambientNumeratorConj (P : Submodule K V) :
    P.baseChange ℂ →ₛₗ[starRingEnd ℂ] P.baseChange ℂ where
  toFun x := ⟨conj (V := V) (x : Carrier (K:=K) V), conjugate_mem_baseChange P x x.property⟩
  map_add' x y := Subtype.ext (conj.map_add (x : Carrier (K:=K) V) (y : Carrier (K:=K) V))
  map_smul' z x := by
    apply Subtype.ext
    exact conj_smul z (x : Carrier (K:=K) V)

/-- Conjugation induced from the ambient space on its genuine subspace quotient. -/
def ambientGradedConjugation (P Q : Submodule K V) :
    GradedQuotient (P.baseChange ℂ) (Q.baseChange ℂ) →ₛₗ[starRingEnd ℂ]
      GradedQuotient (P.baseChange ℂ) (Q.baseChange ℂ) :=
  (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ)).mapQ
    (relativeSubspace (P.baseChange ℂ) (Q.baseChange ℂ))
    (ambientNumeratorConj P) (by
      intro x hx
      change conj (V := V) (x : Carrier (K:=K) V) ∈ Q.baseChange ℂ
      exact conjugate_mem_baseChange Q x hx)

@[simp] theorem ambientGradedConjugation_class (P Q : Submodule K V)
    (x : P.baseChange ℂ) :
    ambientGradedConjugation P Q (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ) x) =
      gradedClass (P.baseChange ℂ) (Q.baseChange ℂ) (ambientNumeratorConj P x) := rfl

/-- The canonical numerator equivalence intertwines the two actual conjugations. -/
theorem ambientNumeratorConj_toBaseChange (P : Submodule K V) (x : Carrier (K:=K) P) :
    ambientNumeratorConj P (Submodule.toBaseChange.toLinearEquiv ℂ P x) =
      Submodule.toBaseChange.toLinearEquiv ℂ P (conj x) := by
  apply Subtype.ext
  change conj (P.subtype.baseChange ℂ x) = P.subtype.baseChange ℂ (conj x)
  exact (baseChange_conj P.subtype x).symm

/-- Comparison with the complexified rational quotient respects canonical conjugation. -/
theorem ambientGradedComparison_conjugation (P Q : Submodule K V) (hQP : Q ≤ P)
    (x : GradedQuotient (P.baseChange ℂ) (Q.baseChange ℂ)) :
    ambientGradedComparison P Q hQP (ambientGradedConjugation P Q x) =
      conj (ambientGradedComparison P Q hQP x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨y, rfl⟩ := (Submodule.toBaseChange.toLinearEquiv ℂ P).surjective x
    change ambientGradedComparison P Q hQP
      (ambientGradedConjugation P Q
        (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
          (Submodule.toBaseChange.toLinearEquiv ℂ P y))) =
      conj (ambientGradedComparison P Q hQP
        (gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
          (Submodule.toBaseChange.toLinearEquiv ℂ P y)))
    rw [ambientGradedConjugation_class, ambientNumeratorConj_toBaseChange,
      ambientGradedComparison_class, ambientGradedComparison_class]
    rw [complexGradedProjection_eq_baseChange]
    exact baseChange_conj (gradedClass P Q) y

/-- The ambient quotient conjugation is an involution, rather than a stipulated symmetry. -/
@[simp] theorem ambientGradedConjugation_involutive (P Q : Submodule K V)
    (x : GradedQuotient (P.baseChange ℂ) (Q.baseChange ℂ)) :
    ambientGradedConjugation P Q (ambientGradedConjugation P Q x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change gradedClass (P.baseChange ℂ) (Q.baseChange ℂ)
      (ambientNumeratorConj P (ambientNumeratorConj P x)) =
      gradedClass (P.baseChange ℂ) (Q.baseChange ℂ) x
    congr 1
    apply Subtype.ext
    exact conj_conj (x : Carrier (K:=K) V)

end CodexAIGC.MixedHodge.FieldAmbientGraded

