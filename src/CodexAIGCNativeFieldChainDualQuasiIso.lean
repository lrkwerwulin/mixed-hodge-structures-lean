import CodexAIGCNativeChainDualHomotopy
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.QuasiIso

/-! Algebraic dualization over a field preserves genuine quasi-isomorphisms.
Exactness is derived from the kernel/range annihilator identities, without
finite-dimensionality or a quasi-isomorphism assumption on the dual map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex Opposite
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {K : Type} [Field K]

lemma field_dual_function_exact {V W Z : Type} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup Z] [Module K V] [Module K W] [Module K Z]
    (f : V →ₗ[K] W) (g : W →ₗ[K] Z) (h : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff] at h ⊢
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, h]

instance moduleDualFunctor_preservesHomology :
    (moduleDualFunctor K).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  have h := hS.unop
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  exact field_dual_function_exact S.g.unop.hom S.f.unop.hom h

lemma dualChainMap_quasiIso {C D : ChainComplex (ModuleCat.{0} K) ℕ}
    (f : C ⟶ D) [QuasiIso f] : QuasiIso (dualChainMap f) := by
  exact inferInstanceAs
    (QuasiIso (((moduleDualFunctor K).mapHomologicalComplex (.up ℕ)).map ((opFunctor _ _).map f.op)))

end CodexAIGC.MixedHodge.NativeSingularCochains
