import CodexAIGCPetersSteenbrinkCh05Sec01DerivedDescent
import CodexAIGCAcyclicMappingConeCriterion
import CodexAIGCNativeSheafComparisonHypercohomologyMate
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Peters–Steenbrink, §5.1.3: cohomological descent, Definitions 5.6 / 5.10

The source criterion is that the *canonical* augmentation comparison
  Z_Y → Rε_* Z_{X_•}
is a quasi-isomorphism. This file defines a precise predicate
on a chosen original-R comparison **already given as a chain map**.
It does NOT claim that every arbitrary map is canonical. Construction of
the canonical unit from geometric augmentation and the constant pullback
is a separate theorem and proof obligation.

The cone obstruction is the ACTUAL mathlib mapping cone on this map.
In particular `isDescent` is not an arbitrary free Prop, but `QuasiIso`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
open CategoryTheory Opposite
open CategoryTheory.Limits
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafCoefficients

variable (R : Type) [CommRing R]
  (X : SemiSimplexCategoryᵒᵖ ⥤ TopCat)

/-- A concrete comparison of the *constant* sheaf on Y to a chosen
Godement representative of the derived augmentation.
The pullback-constant isomorphisms carry the actual levelwise lattices.
The comparison's canonicality is an additional construction obligation
rather than silently supplied by the input. -/
structure ConstantDescentComparison
    (A : RawAugmentedSemiSheaf R X)
    [HasColimits (ModuleSheaf R A.Y)] where
  model : DerivedAugmentationGodementCandidate R X A
  constantPullback : ∀ n : SemiSimplexCategory,
    (TopCat.Sheaf.pullback (ModuleCat R) (A.ε n)).obj
      (CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.constantSheaf R A.Y) ≅
      A.sheaf n
  η :
    CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.constantComplex R A.Y ⟶
      DerivedAugmentationGodementCandidate.derivedDirectImage R X model

/-- Definition 5.6 relative to a genuinely specified augmentation map:
it is a quasi-isomorphism of *sheaf cochain complexes*, not merely
an isomorphism on one chosen global cohomology group. -/
def ConstantDescentComparison.IsCohomologicalDescent
    {A : RawAugmentedSemiSheaf R X} [HasColimits (ModuleSheaf R A.Y)]
    (D : ConstantDescentComparison R X A) : Prop :=
  QuasiIso D.η

/-- Remark 5.11: the actual cone of the augmentation comparison,
with ordinary sheaf cohomology in every degree. -/
def ConstantDescentComparison.obstructionCone
    {A : RawAugmentedSemiSheaf R X} [HasColimits (ModuleSheaf R A.Y)]
    (D : ConstantDescentComparison R X A) :
    CochainComplex (ModuleSheaf R A.Y) ℤ :=
  CochainComplex.mappingCone D.η

/-- Remark 5.11, the homological criterion of descent.
This is not treated as a definition: its proof via the long exact
cohomology sequence of the actual mapping cone remains deferred. -/
theorem remark_5_11_coneCriterion
    {A : RawAugmentedSemiSheaf R X} [HasColimits (ModuleSheaf R A.Y)]
    (D : ConstantDescentComparison R X A) :
    ConstantDescentComparison.IsCohomologicalDescent R X D ↔
      ∀ n : ℤ, IsZero
        ((ConstantDescentComparison.obstructionCone R X D).homology n) := by
  change QuasiIso D.η ↔
    ∀ n : ℤ, IsZero ((CochainComplex.mappingCone D.η).homology n)
  constructor
  · intro h n
    have ha : (CochainComplex.mappingCone D.η).Acyclic :=
      (CodexAIGC.MixedHodge.AcyclicResolution.mappingCone_acyclic_iff_quasiIso D.η).2 h
    exact ((CochainComplex.mappingCone D.η).exactAt_iff_isZero_homology n).1 (ha n)
  · intro h
    apply (CodexAIGC.MixedHodge.AcyclicResolution.mappingCone_acyclic_iff_quasiIso D.η).1
    intro n
    exact ((CochainComplex.mappingCone D.η).exactAt_iff_isZero_homology n).2 (h n)

/-- The target of the derived-comparison theorem is genuinely bounded below:
this is a consequence of both nonnegative Godement and semisimplex degrees.
A proof from the signed total-complex support is still required. -/
theorem augmentedGodement_total_boundedBelow
    {A : RawAugmentedSemiSheaf R X} [HasColimits (ModuleSheaf R A.Y)]
    (G : DerivedAugmentationGodementCandidate R X A) :
    ∃ b : ℤ,
      (DerivedAugmentationGodementCandidate.derivedDirectImage R X G).IsStrictlyGE b := by
  sorry

/-- Equation (V–10): a quasi-isomorphic constant-sheaf augmentation induces
an isomorphism of *actual derived sheaf cohomology* on Y. The additional
natural comparison with the semisimplicial Godement total is (V–9). -/
theorem descent_hypercohomology_iso
    {A : RawAugmentedSemiSheaf R X} [HasColimits (ModuleSheaf R A.Y)]
    (D : ConstantDescentComparison R X A)
    (h : ConstantDescentComparison.IsCohomologicalDescent R X D)
    (n : ℤ) :
    let target : CochainComplex.Plus (ModuleSheaf R A.Y) :=
      ⟨DerivedAugmentationGodementCandidate.derivedDirectImage R X D.model,
        augmentedGodement_total_boundedBelow R X D.model⟩
    IsIso ((hypercohomologyComparisonFunctor A.Y R n).map
      (⟨D.η⟩ :
        CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.constantPlus R A.Y ⟶ target)) := by
  exact hypercohomologyComparisonFunctor_inverts A.Y R n _ h

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
