import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMixedStatements
import CodexAIGCPetersSteenbrinkCh05Sec03HodgeCharacter
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Peters–Steenbrink Chapter V §5.5.2, Definition 5.52,
# Propositions 5.53–5.54 and Hodge-character formula (V–18)

For a *genuine* algebraic compactification U↪X with closed boundary
T=X\U, compact-support cohomology is defined by the actual relative
singular cochain mapping cone H^k(X,T;Q). The compactifying ambient
is a proper C-scheme; open and closed pieces are actual scheme
immersions and compatible continuous maps on their complex points,
with disjoint covering of the underlying scheme.

The MHS existence, invariance and weight-bounds are deferred theorems,
not fields of an arbitrary pair. The input "analytic realization" still
requires the independent canonical-analytic-topology theorem for
arbitrary singular schemes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CategoryTheory
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- The actual compactification U↪X with the closed algebraic boundary
T and the required identity X = U ⊔ T on the underlying schemes. -/
structure AlgebraicCompactification (U : ComplexVariety)
    (AU : Analytification U) where
  ambient : ComplexVariety
  ambientAn : Analytification ambient
  proper : AlgebraicGeometry.IsProper ambient.toBase
  openInclusion : AlgebraicAnalyticMap U ambient AU ambientAn
  openImmersion : AlgebraicGeometry.IsOpenImmersion openInclusion.algebraic
  boundary : ComplexVariety
  boundaryAn : Analytification boundary
  boundaryInclusion : AlgebraicAnalyticMap boundary ambient boundaryAn ambientAn
  closedImmersion : AlgebraicGeometry.IsClosedImmersion boundaryInclusion.algebraic
  closedEmbedding : Topology.IsClosedEmbedding boundaryInclusion.analytic
  covering : Set.range openInclusion.algebraic ∪
    Set.range boundaryInclusion.algebraic = Set.univ
  disjoint : Disjoint (Set.range openInclusion.algebraic)
    (Set.range boundaryInclusion.algebraic)

/-- The exact relative cohomology H^k(X,T;Q), which models H_c^k(U;Q).
This definition is on the genuine mapping cone of the boundary map. -/
abbrev compactSupportBetti {U : ComplexVariety} {AU : Analytification U}
    (C : AlgebraicCompactification U AU) (k : ℤ) : ModuleCat ℚ :=
  RelativeBetti C.boundaryInclusion k

/-- Definition 5.52, mixed Hodge structure on the genuine
compactification-pair cohomology; the mixed structure is not assumed. -/
theorem definition_5_52
    {U : ComplexVariety} {AU : Analytification U}
    (C : AlgebraicCompactification U AU) (k : ℤ) :
    Nonempty (MixedStructureOnRelative C.boundaryInclusion k) :=
  proposition_5_46_mhs C.boundaryInclusion k

/-- An actual proper birational modification of compactifications,
which is the identity on their shared open U, and sends the
new boundary to the old boundary. -/
structure ProperCompactificationModification
    {U : ComplexVariety} {AU : Analytification U}
    (C D : AlgebraicCompactification U AU) where
  modification : AlgebraicAnalyticMap D.ambient C.ambient D.ambientAn C.ambientAn
  proper : AlgebraicGeometry.IsProper modification.algebraic
  identity_on_U :
    D.openInclusion.algebraic ≫ modification.algebraic =
      C.openInclusion.algebraic
  boundaryMap : AlgebraicAnalyticMap D.boundary C.boundary
    D.boundaryAn C.boundaryAn
  boundary_comm :
    boundaryMap.algebraic ≫ C.boundaryInclusion.algebraic =
      D.boundaryInclusion.algebraic ≫ modification.algebraic

/-- The former abstract linear-equivalence target for Proposition 5.53.
This is only a proposition to be supplied with geometric hypotheses, not
an unconditional theorem: arbitrary point-bijection topologies do not
satisfy compactification invariance. The certified Euclidean theorem is
stated for the prescribed map in EuclideanCompactificationNaturality. -/
def Proposition553LinearEquivGoal
    {U : ComplexVariety} {AU : Analytification U}
    (C D : AlgebraicCompactification U AU)
    (_f : ProperCompactificationModification C D) (k : ℤ) : Prop :=
  Nonempty (compactSupportBetti C k ≃ₗ[ℚ] compactSupportBetti D k)

/-- Proposition 5.54, the weight restriction [0,k] for compactly
supported H^k(U). A suitable mixed Hodge structure is asserted to
exist; an arbitrary unrelated mixed Hodge filtration is NOT assumed
to have this property. -/
theorem proposition_5_54_weight
    {U : ComplexVariety} {AU : Analytification U}
    (C : AlgebraicCompactification U AU) (k : ℕ) :
    ∃ H : MixedStructureOnRelative C.boundaryInclusion k,
      ∀ m : ℤ, RelativeWeightOccurs H m →
        0 ≤ m ∧ m ≤ (k : ℤ) := by
  sorry

/-- Genuine field-MHS category object on the original
relative cohomology H^k(X,T;Q). -/
def compactSupportMixedObject
    {U : ComplexVariety} {AU : Analytification U}
    {C : AlgebraicCompactification U AU} {k : ℤ}
    (H : MixedStructureOnRelative C.boundaryInclusion k) :
    FieldMixedHodgeCat ℚ := by
  letI := H.finite
  exact { carrier := compactSupportBetti C k, hodge := H.mixed }

/-- Definition (V–18), compact-support Hodge–Grothendieck class:
χ^c_Hdg(U)=sum_k (-1)^k [H_c^k(U;Q)], an actual finite sum in
the pure Hodge K₀ group. Finiteness of the sum needs an actual
cohomological support condition, not an infinite formal series. -/
def compactSupportHodgeEuler
    {U : ComplexVariety} {AU : Analytification U}
    (C : AlgebraicCompactification U AU)
    (H : ∀ k : ℤ, MixedStructureOnRelative C.boundaryInclusion k)
    (support : Finset ℤ) :
    CoefficientPureGrothendieckGroup ℚ :=
  ∑ k ∈ support,
    if Even k
    then FieldMixedHodgeCat.pureGrothendieckClass
      (compactSupportMixedObject (H k))
    else -(FieldMixedHodgeCat.pureGrothendieckClass
      (compactSupportMixedObject (H k)))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
