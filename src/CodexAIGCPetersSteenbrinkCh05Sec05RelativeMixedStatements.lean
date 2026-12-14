import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains
import CodexAIGCPetersSteenbrinkCh05Sec03SingularCohomology
import CodexAIGCFieldMixedHodgeNumbers
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Peters–Steenbrink Chapter V §5.5.1, Proposition 5.46 and Corollary 5.47

For an actual morphism of finite-type C-schemes, with a continuous map
compatible with its maps of genuine C-valued points, the relative
cohomology of the topological map is the ACTUAL homology of
  Cone(C*(V,Q) → C*(U,Q))[-1].
The existence of mixed Hodge structures on this underlying rational
cohomology, and the exact mixed Hodge long exact sequence, are statements
with deferred proofs. Neither conclusion is an axiom of the input.

The analytic realization of an arbitrary singular scheme needs a
canonical Euclidean topology; the current Analytification records
only its complex points and a chosen topological space. A separate
analytic-comparison work package is required to justify that choice.
This file does not claim a canonical realization has been constructed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- An actual scheme map over C, with a compatible continuous map on
the chosen complex-analytic realizations. -/
structure AlgebraicAnalyticMap
    (U V : ComplexVariety)
    (AU : Analytification U) (AV : Analytification V) where
  algebraic : U.scheme ⟶ V.scheme
  over : algebraic ≫ V.toBase = U.toBase
  analytic : AU.space ⟶ AV.space
  compatiblePoints : ∀ x : AU.space,
    ((AV.pointEquiv (analytic x)).val) =
      ((AU.pointEquiv x).val ≫ algebraic)

/-- The true relative rational cohomology object of f, not a
vector space added as a field of the model. -/
abbrev RelativeBetti
    {U V : ComplexVariety}
    {AU : Analytification U} {AV : Analytification V}
    (f : AlgebraicAnalyticMap U V AU AV) (n : ℤ) : ModuleCat ℚ :=
  relativeSingularCohomology f.analytic n

/-- A genuine mixed Hodge structure on the actual relative cohomology
of the associated continuous map, and its finiteness. -/
structure MixedStructureOnRelative
    {U V : ComplexVariety}
    {AU : Analytification U} {AV : Analytification V}
    (f : AlgebraicAnalyticMap U V AU AV) (n : ℤ) where
  finite : FiniteDimensional ℚ (RelativeBetti f n)
  mixed : letI := finite
    FieldMixedHodgeStructure ℚ (RelativeBetti f n)

/-- Proposition 5.46, existence of mixed Hodge structures on actual
relative cohomology H^n(V,U;Q), for an algebraic morphism f:U→V.
Naturality/exactness is recorded as a separate statement below. -/
theorem proposition_5_46_mhs
    {U V : ComplexVariety}
    {AU : Analytification U} {AV : Analytification V}
    (f : AlgebraicAnalyticMap U V AU AV) (n : ℤ) :
    Nonempty (MixedStructureOnRelative f n) := by
  sorry

/-- Weight m occurs in the ACTUAL relative MHS iff Gr_m^W is nonzero. -/
def RelativeWeightOccurs
    {U V : ComplexVariety}
    {AU : Analytification U} {AV : Analytification V}
    {f : AlgebraicAnalyticMap U V AU AV} {n : ℤ}
    (H : MixedStructureOnRelative f n) (m : ℤ) : Prop := by
  letI := H.finite
  exact ¬ Subsingleton (H.mixed.weight.Graded m)

/-- Corollary 5.47(i): the canonical relative MHS for smooth U,V
has weights [k-1,2k]. Existential form fixes the previously false
assertion for every arbitrary H on relative singular cohomology. -/
theorem corollary_5_47_smooth
    {U V : ComplexVariety}
    {AU : Analytification U} {AV : Analytification V}
    [AlgebraicGeometry.Smooth U.toBase]
    [AlgebraicGeometry.Smooth V.toBase]
    (f : AlgebraicAnalyticMap U V AU AV) (k : ℕ) :
    ∃ H : MixedStructureOnRelative f k,
      ∀ m : ℤ, RelativeWeightOccurs H m →
        (k : ℤ)-1 ≤ m ∧ m ≤ 2*(k : ℤ) := by
  sorry

/-- Corollary 5.47(ii): for compact U,V, the induced relative MHS
has weights in [0,k]. Canonical filtered-cone construction is pending.
The actual compactness hypotheses are on the analytic topologies. -/
theorem corollary_5_47_compact
    {U V : ComplexVariety}
    {AU : Analytification U} {AV : Analytification V}
    [CompactSpace AU.space] [CompactSpace AV.space]
    (f : AlgebraicAnalyticMap U V AU AV) (k : ℕ) :
    ∃ H : MixedStructureOnRelative f k,
      ∀ m : ℤ, RelativeWeightOccurs H m →
        0 ≤ m ∧ m ≤ (k : ℤ) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
