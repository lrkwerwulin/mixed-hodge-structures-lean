import CodexAIGCFieldPolarization
import CodexAIGCFieldMixedStrictness
import CodexAIGCFieldMixedTateShift
import CodexAIGCFieldMixedHodgeNumbers

/-!
# Peters–Steenbrink, Mixed Hodge Structures, §3.1 (statement-only continuation)

Source: Chapter 3, printed pages 62–66, Definition 3.1,
Lemma–Definition 3.4, Corollary 3.6, Criterion 3.10.

Do NOT replace the already formalized mixed Hodge structures, graded pieces,
Deligne splitting, strictness, Hodge numbers, and Tate shifts. This file is an
additive, book-numbered interface. Criterion 3.10 follows the AUTHOR'S OFFICIAL ERRATA (Alexander Betts, 2018):
strictness for each intersection F^p ∩ W_m is required in addition to the
separate-filtration conditions. Proof remains deferred.

Scope: finite-dimensional vector spaces over a field K embedded in R.
The book's full noetherian-coefficient-ring version has not been claimed.
-/

noncomputable section
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01

variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
    [IsScalarTower K ℝ ℂ]
variable {A B C : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]

open CodexAIGC.MixedHodge

/-- Definition 3.1: an MHS is graded-polarizable if *every actual* weight
graded piece admits a polarization in the sense of Definition 2.9.
This is existence of genuine bilinear forms, not an added choice of forms. -/
def IsGradedPolarizable (H : FieldMixedHodgeStructure K B) : Prop :=
  ∀ n : ℤ, Nonempty (FieldPolarization (H.gradedPure n))

/-- Corollary 3.6, weight part, reusing the existing proof. -/
theorem corollary_3_6_weight
    {H : FieldMixedHodgeStructure K A} {H' : FieldMixedHodgeStructure K B}
    (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    (H.weight.step n).map f.linear =
      LinearMap.range f.linear ⊓ H'.weight.step n :=
  f.weight_step_map_eq n

/-- Corollary 3.6, Hodge part, reusing the existing proof. -/
theorem corollary_3_6_hodge
    {H : FieldMixedHodgeStructure K A} {H' : FieldMixedHodgeStructure K B}
    (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.hodge.step p :=
  f.hodge_step_map_eq p

/-- A *bare* bifiltered short exact sequence of vector spaces, with MHS only
on the two ends. This is the precise input of Criterion 3.10.
No purity assumption is made for the middle term. -/
structure Criterion310Data (K A B C : Type*)
    [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C] where
  left : FieldMixedHodgeStructure K A
  right : FieldMixedHodgeStructure K C
  middleWeight : IncreasingFiltration K B
  middleHodge : DecreasingFiltration ℂ (ℂ ⊗[K] B)
  f : A →ₗ[K] B
  g : B →ₗ[K] C
  exact : Function.Exact f g
  f_injective : Function.Injective f
  g_surjective : Function.Surjective g
  f_weight_preserves :
    ∀ n : ℤ, (left.weight.step n).map f ≤ middleWeight.step n
  g_weight_preserves :
    ∀ n : ℤ, (middleWeight.step n).map g ≤ right.weight.step n
  f_hodge_preserves :
    left.hodge.Preserves middleHodge (f.baseChange ℂ)
  g_hodge_preserves :
    middleHodge.Preserves right.hodge (g.baseChange ℂ)

namespace Criterion310Data

/-- The middle filtrations actually induce the pure structures on all
weight-graded quotients (the nontrivial condition in Definition 3.1). -/
def MiddleIsMixed (D : Criterion310Data K A B C) : Prop :=
  ∀ n : ℤ, IsRealPure n
    (inducedRealFieldGradedHodge D.middleWeight D.middleHodge n)

/-- Officially corrected Criterion 3.10 (authors' errata, item 4).
The arrows must be strict for F, W, AND each intersection F^p ∩ W_m.
This is not the weaker separately-strict condition of the uncorrected print. -/
def BothStrict (D : Criterion310Data K A B C) : Prop :=
  (∀ n : ℤ, CodexAIGC.FilteredLinearMap.Strict D.f
      (D.left.weight.step n) (D.middleWeight.step n)) ∧
  (∀ n : ℤ, CodexAIGC.FilteredLinearMap.Strict D.g
      (D.middleWeight.step n) (D.right.weight.step n)) ∧
  (∀ p : ℤ, CodexAIGC.FilteredLinearMap.Strict (D.f.baseChange ℂ)
      (D.left.hodge.step p) (D.middleHodge.step p)) ∧
  (∀ p : ℤ, CodexAIGC.FilteredLinearMap.Strict (D.g.baseChange ℂ)
      (D.middleHodge.step p) (D.right.hodge.step p)) ∧
  (∀ p n : ℤ, CodexAIGC.FilteredLinearMap.Strict (D.f.baseChange ℂ)
      (D.left.hodge.step p ⊓ D.left.weight.fieldComplexify.step n)
      (D.middleHodge.step p ⊓ D.middleWeight.fieldComplexify.step n)) ∧
  (∀ p n : ℤ, CodexAIGC.FilteredLinearMap.Strict (D.g.baseChange ℂ)
      (D.middleHodge.step p ⊓ D.middleWeight.fieldComplexify.step n)
      (D.right.hodge.step p ⊓ D.right.weight.fieldComplexify.step n))

/-- Criterion 3.10 as corrected by the authors' official errata (item 4,
Alexander Betts, 2018). No uncorrected theorem is retained. Proof is deferred;
this declaration has a deliberate sorryAx until formal verification. -/
theorem criterion_3_10 (D : Criterion310Data K A B C) :
    D.MiddleIsMixed ↔ D.BothStrict := by
  sorry

end Criterion310Data
end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
