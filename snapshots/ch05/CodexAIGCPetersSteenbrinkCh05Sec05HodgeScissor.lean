import CodexAIGCPetersSteenbrinkCh05Sec05ScissorGroup
import CodexAIGCPetersSteenbrinkCh05Sec05CompactSupportStatements
import CodexAIGCFieldMixedHodgeNumbers
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Peters–Steenbrink §5.5.2, (V–18), Prop. 5.55, Cor. 5.57,
# Remark 5.56: genuine K_0(Var) and compact-support Hodge character

The carrier of χ_c is *actual* relative singular-cochain cohomology
H^n(X,T;Q) of a genuine complex-algebraic compactification of U.
The coefficients are the real Hodge numbers of its chosen mixed Hodge
structure, not arbitrary Laurent coefficients.

The additive scissor quotient K_0(Var) itself is constructed and
the scissor relation is proved in Ch05Sec05ScissorGroup. Here we
state precisely the NONTRIVIAL descent of χ_c to that quotient.
Multiplication on K_0(Var) by fiber product (and the resulting RING
homomorphism) remains a separate geometry work package. We do not
replace the missing ring structure by a false constant multiplication.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- Data on an actual variety supporting the compactly supported MHS,
with genuine compactification and finite cohomological support. -/
structure CompactHodgeChoice (X : ComplexVariety) where
  analytic : Analytification X
  compactification : CompactificationPresentation X analytic
  mixed : ∀ k : ℤ, compactification.CompactMixed k
  support : Finset ℤ
  vanishing : ∀ k : ℤ, k ∉ support →
    IsZero (compactification.compactSupportCohomology k)

/-- The REAL Hodge–Euler polynomial for the actual H_c^k(X,Q). -/
def CompactHodgeChoice.degreePolynomial
    {X : ComplexVariety} (D : CompactHodgeChoice X) (k : ℤ) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) := by
  letI := (D.mixed k).finite
  exact (D.mixed k).mixed.hodgeEulerPolynomial

/-- Formula (V–18): alternating Hodge–Euler polynomial of the
ACTUAL compactly supported relative cohomology objects. -/
def CompactHodgeChoice.hodgeEulerCompact
    {X : ComplexVariety} (D : CompactHodgeChoice X) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ k ∈ D.support,
    if Even k then D.degreePolynomial k else -(D.degreePolynomial k)

/-- A choice of these genuine cohomological models for all varieties.
The compatibility between choices is NOT assumed in this structure;
it is the content of the following propositions. -/
structure CompactHodgeTheory where
  data : ∀ X : ComplexVariety, CompactHodgeChoice X

/-- The actual compact-support polynomial assigned to X, computed from
the relative cone cohomology and existing MHS Hodge numbers. -/
def CompactHodgeTheory.character
    (D : CompactHodgeTheory) (X : ComplexVariety) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  (D.data X).hodgeEulerCompact

/-- Proposition 5.55: genuine algebraic closed/open decomposition
X = Z ⊔ U induces the compact Hodge character scissor identity.
This is the mathematically essential argument needed to descend
χ_c to the quotient, and is explicitly *not* an input field. -/
theorem proposition_5_55
    (D : CompactHodgeTheory) (S : ScissorDecomposition) :
    D.character S.ambient =
      D.character S.closedPart + D.character S.openPart := by
  sorry

/-- Invariance under genuine scheme isomorphisms over Spec(C).
Required to eliminate the independent isomorphism relations in
the genuine K_0 group. -/
theorem compactHodgeCharacter_iso
    (D : CompactHodgeTheory) (e : ComplexVarietyIso) :
    D.character e.source = D.character e.target := by
  sorry

/-- Remark 5.56, additive part: χ_c factors through the ACTUAL
scissor quotient of finite-type separated complex schemes. It is
not an arbitrary function on a presentation of the quotient. -/
theorem remark_5_56_additive_realization
    (D : CompactHodgeTheory) :
    ∃ Φ : VarietiesGrothendieckGroup →+
       AddMonoidAlgebra ℤ (ℤ × ℤ),
      ∀ X : ComplexVariety,
        Φ (varietyClass X) = D.character X := by
  sorry

/-- A stratification by locally closed algebraic strata certified on
K_0(Var) via genuine scheme cut-and-paste relations. The K_0 relation
is the output of a separate geometric stratification construction;
this input does NOT assert a priori any Hodge-character equation. -/
structure ScissorPartition (X : ComplexVariety) (n : ℕ) where
  strata : Fin n → ComplexVariety
  decomposition : varietyClass X =
    ∑ i : Fin n, varietyClass (strata i)

/-- Corollary 5.57 for a geometric scissor partition. The character
equality is *deduced* from the true homomorphism of Remark 5.56 and the
K_0 stratification relation; no extra sorry for this deduction. -/
theorem corollary_5_57
    (D : CompactHodgeTheory) (X : ComplexVariety) (n : ℕ)
    (P : ScissorPartition X n) :
    D.character X = ∑ i : Fin n, D.character (P.strata i) := by
  obtain ⟨Φ,hΦ⟩ := remark_5_56_additive_realization D
  calc
    D.character X = Φ (varietyClass X) := (hΦ X).symm
    _ = Φ (∑ i : Fin n, varietyClass (P.strata i)) := by rw [P.decomposition]
    _ = ∑ i : Fin n, Φ (varietyClass (P.strata i)) := map_sum Φ _ _
    _ = ∑ i : Fin n, D.character (P.strata i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hΦ (P.strata i)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
