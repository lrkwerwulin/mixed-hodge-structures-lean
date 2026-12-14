import CodexAIGCCochainHomologyClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory
variable {K : Type u} [Field K]

def actualCochainWeighted (C : CochainComplex (ModuleCat.{u} K) ℤ) : WeightedCochainComplex.{u} K where
  complex := C
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases ha : a<0 <;> simp [IncreasingFiltration.concentrated,ha]

def actualCochainProjection (C : CochainComplex (ModuleCat.{u} K) ℤ) (n : ℤ) :=
  (actualCochainWeighted C).cohomologyProjection n

/-- The actual quotient-to-mathlib-homology projection depends only on the
cochain complex, independently of auxiliary weight filtrations. -/
theorem cohomologyProjection_eq_actual (C : WeightedCochainComplex.{u} K) (n : ℤ) :
    C.cohomologyProjection n = actualCochainProjection C.complex n := rfl
end CodexAIGC.MixedHodge.WeightedCochainComplex
