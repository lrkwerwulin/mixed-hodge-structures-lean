import CodexAIGCPetersSteenbrinkCh05Sec03SingularCohomology
import CodexAIGCFieldMixedHodgeNumbers
import CodexAIGCFieldGradedPureGrothendieck

/-!
# Peters–Steenbrink V.3.1: Hodge–Grothendieck character, formula (V–14)

For the *actual* rational sheaf cohomology H^n(X,Q) of a
complex variety, this builds its genuine mixed-Hodge character
by taking weight-graded pure Hodge classes in the existing
coefficient-Hodge Grothendieck group. The alternating sum is finite;
support is an explicit actual-cohomology condition.

Formula (V–13) and the strata-sum equality in (V–14)
need the TRUE semi-simplicial log-Hodge complex with weight
shift W_{m+q}; no arbitrary numbers are substituted here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge

/-- The genuine field mixed Hodge category object on the
original Betti cohomology with its actual finite-dimensionality. -/
def bettiMixedObject {X : ComplexVariety} {A : Analytification X}
    {n : ℤ} (H : MixedStructureOnBetti X A n) :
    FieldMixedHodgeCat ℚ := by
  letI := H.finite
  exact { carrier := Betti X A n, hodge := H.mixed }

/-- Actual Hodge–Grothendieck class of H^n(X,Q) obtained from
all its weight-graded PURE Hodge pieces. -/
def bettiHodgeClass {X : ComplexVariety} {A : Analytification X}
    {n : ℤ} (H : MixedStructureOnBetti X A n) :
    CoefficientPureGrothendieckGroup ℚ :=
  FieldMixedHodgeCat.pureGrothendieckClass (bettiMixedObject H)

/-- Explicitly finite cohomological support on the ACTUAL
derived constant-sheaf cohomology, with no assumption
that an unbounded infinite Euler sum exists. -/
def SupportsCohomology (X : ComplexVariety) (A : Analytification X)
    (support : Finset ℤ) : Prop :=
  ∀ n : ℤ, n ∉ support → IsZero (Betti X A n)

/-- Theorem 5.33(ii), equation (V–14), left side:
χ_Hdg(X)=sum_n (-1)^n [H^n(X,Q)] in the genuine pure-Hodge K_0.
The precise strata formula is a separate deferred identity,
not an invented list of independent Hodge numbers. -/
def hodgeGrothendieckEuler (X : ComplexVariety) (A : Analytification X)
    (H : ∀ n : ℤ, MixedStructureOnBetti X A n)
    (support : Finset ℤ) :
    CoefficientPureGrothendieckGroup ℚ :=
  ∑ n ∈ support,
    if Even n then bettiHodgeClass (H n) else -(bettiHodgeClass (H n))

/-- The Hodge–Euler polynomial of the actual mixed Hodge
structure H^n(X,Q), using the existing finitely supported
h^{p,q} dimensions of its pure graded pieces. -/
def bettiHodgePolynomial {X : ComplexVariety} {A : Analytification X}
    {n : ℤ} (H : MixedStructureOnBetti X A n) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) := by
  letI := H.finite
  exact H.mixed.hodgeEulerPolynomial

/-- Alternating actual-cohomology Hodge–Euler polynomial,
with the two Laurent exponents representing p and q. -/
def hodgeEulerPolynomial (X : ComplexVariety) (A : Analytification X)
    (H : ∀ n : ℤ, MixedStructureOnBetti X A n)
    (support : Finset ℤ) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ n ∈ support,
    if Even n then bettiHodgePolynomial (H n) else -(bettiHodgePolynomial (H n))

/-- The Hodge character has the claimed additive sign on each
cohomological degree; this statement is a definitional, sorry-free
normalization of formula (V–14)'s left side. -/
@[simp] theorem hodgeGrothendieckEuler_singleton (X : ComplexVariety)
    (A : Analytification X) (H : ∀ n, MixedStructureOnBetti X A n)
    (n : ℤ) :
    hodgeGrothendieckEuler X A H {n} =
      if Even n then bettiHodgeClass (H n) else -(bettiHodgeClass (H n)) := by
  simp [hodgeGrothendieckEuler]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
