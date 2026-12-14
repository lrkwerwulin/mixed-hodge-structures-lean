import CodexAIGCKoszulInitialStalkStabilization
import CodexAIGCKoszulPositiveStalkStabilization
import CodexAIGCSheafStalkHomologyReflection
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.KoszulFiniteTransitionHomology

open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Every nonnegative degree within a finite stage stabilizes, including
the initial stage, degree zero, the finite top and internal degrees. -/
theorem stalk_isIso (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    IsIso (homologyMap
      (((SheafFilteredQuasiIsoDetection.stalk ℚ X.space x).mapHomologicalComplex (.up ℕ)).map
        (Classical.choose (exists_koszulTransitionNat D p))) q) := by
  by_cases hq₀ : q = 0
  · subst q
    apply AdjacentHomologyMap.isIso_of_adjacent _ 0 0 1 (by simp) (by simp)
    change IsIso (ShortComplex.homologyMap (KoszulBottomStalkStabilization.transition D p x))
    cases p with
    | zero => exact KoszulInitialStalkStabilization.homology_isIso D x
    | succ a => exact KoszulBottomStalkStabilization.homology_isIso D a x
  · exact KoszulPositiveStalkStabilization.homology_isIso D p q (by omega) hq x

theorem nat_isIso (p q : ℕ) (hq : q ≤ p) :
    IsIso (homologyMap (Classical.choose (exists_koszulTransitionNat D p)) q) :=
  SheafStalkHomologyReflection.isIso_of_stalks _ q (stalk_isIso D p q hq)

/-- Extension from natural to integer degrees preserves the actual
transition and its canonical homology-map normalization. -/
theorem quasiIsoAt (p q : ℕ) (hq : q ≤ p) :
    QuasiIsoAt (koszulTransition D p) (q : ℤ) := by
  apply (HomologicalComplex.quasiIsoAt_extendMap_iff
    (Classical.choose (exists_koszulTransitionNat D p)) ComplexShape.embeddingUpNat
      (j := q) (hj' := rfl)).2
  exact (quasiIsoAt_iff_isIso_homologyMap _ q).2 (nat_isIso D p q hq)

theorem isIso (p q : ℕ) (hq : q ≤ p) :
    IsIso (homologyMap (koszulTransition D p) (q : ℤ)) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).1 (quasiIsoAt D p q hq)

end CodexAIGC.KoszulFiniteTransitionHomology

#print axioms CodexAIGC.KoszulFiniteTransitionHomology.stalk_isIso
#print axioms CodexAIGC.KoszulFiniteTransitionHomology.nat_isIso
#print axioms CodexAIGC.KoszulFiniteTransitionHomology.quasiIsoAt
