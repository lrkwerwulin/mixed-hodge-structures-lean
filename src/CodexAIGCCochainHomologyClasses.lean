import CodexAIGCGenericHomologyComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory
variable {K : Type v} [Field K]
def trivialWeight (C : WeightedCochainComplex.{u} K) : WeightedCochainComplex.{u} K where
  complex := C.complex
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases ha : a<0 <;> simp [IncreasingFiltration.concentrated,ha]
def unfilteredMap {C D : WeightedCochainComplex.{u} K} (f : C.complex ⟶ D.complex) :
    Map C.trivialWeight D.trivialWeight where
  chainMap := f
  weight_preserves := by
    intro i a
    by_cases ha : a<0 <;> simp [trivialWeight,IncreasingFiltration.concentrated,ha]
theorem actualHomologyMap_projection {C D : WeightedCochainComplex.{u} K}
    (f : C.complex ⟶ D.complex) (n : ℤ) :
    (HomologicalComplex.homologyMap f n).hom.comp (C.cohomologyProjection n) =
    (D.cohomologyProjection n).comp ((unfilteredMap f).cochainCyclesLinear n) := by
  have hh := (unfilteredMap f).cohomologyLinear_projection n
  rw [(unfilteredMap f).cohomologyLinear_eq_homologyMap n] at hh
  exact hh
end CodexAIGC.MixedHodge.WeightedCochainComplex
