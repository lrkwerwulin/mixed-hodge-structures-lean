import CodexAIGCLogWeightCoreOperations
import CodexAIGCLogWeightPositiveExact
import CodexAIGCLogarithmicWeightBelow
import CodexAIGCLogarithmicNonpositiveGradedCohomology

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogWeightGradeConcentration

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Every grade of the original logarithmic weight filtration has
cohomology concentrated in its own degree. -/
theorem homology_zero (m n : ℤ) (hn : n ≠ m) :
    IsZero (((logWeight D).graded m).homology n) := by
  by_cases hlow : n < m
  · exact LogarithmicWeightBelow.homology_zero D m n hlow
  by_cases hm : m ≤ 0
  · exact LogarithmicNonpositiveGradedCohomology.homology_zero D m n hm hn
  let k := (m-1).toNat
  have hk₀ : (k : ℤ) = m-1 := Int.toNat_of_nonneg (by omega)
  have hk : ((k+1 : ℕ) : ℤ) = m := by omega
  have h := LogWeightPositiveExact.homology_zero D k n (by omega)
    (fun j V p a ha => CodexLogWeightDifferentialClosure.membership D V p j ha)
    (fun h V p a ha => CodexLogWeightOrderProof.membership_mono D V p h ha)
    (fun {_} _ {_} {_} e z hz => (CodexLocalLogExpressionDifferential.analytic e z hz).differentiableAt)
    (fun {_} _ {_} {_} e => ⟨CodexLocalLogExpressionDifferential.derivative e,
      CodexLocalLogExpressionDifferential.derivative_evaluate e⟩)
  exact hk ▸ h

#print axioms homology_zero

end CodexAIGC.LogWeightGradeConcentration
