import CodexAIGCNativeChainDualHomotopy
import CodexAIGCComplexCohomologyFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-! Cohomology of algebraic dual cochains is the dual of actual homology
over a field. Only homology in the specified degree must be finite. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CodexAIGC.FieldDualCohomology

open MixedHodge MixedHodge.NativeSingularCochains

variable (K : Type) [Field K]

instance dual_preservesHomology : (moduleDualFunctor K).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  have h := hS.unop
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  change Function.Exact S.f.unop.hom.dualMap S.g.unop.hom.dualMap
  change Function.Exact S.g.unop.hom S.f.unop.hom at h
  rw [LinearMap.exact_iff] at h ⊢
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, h]

def homologyIso (C : ChainComplex (ModuleCat K) ℕ) (n : ℕ) :
    (dualChainCochainComplex C).homology n ≅ ModuleCat.of K (Module.Dual K (C.homology n)) :=
  mappedCohomologyIso (moduleDualFunctor K) C.op n ≪≫
    (moduleDualFunctor K).mapIso (C.homologyOp n)

theorem homology_finite (C : ChainComplex (ModuleCat K) ℕ) (n : ℕ)
    [Module.Finite K ((dualChainCochainComplex C).homology n)] :
    Module.Finite K (C.homology n) := by
  apply (Module.finite_dual_iff K).mp
  exact Module.Finite.equiv (homologyIso K C n).toLinearEquiv

end CodexAIGC.FieldDualCohomology

#print axioms CodexAIGC.FieldDualCohomology.homologyIso
#print axioms CodexAIGC.FieldDualCohomology.homology_finite
