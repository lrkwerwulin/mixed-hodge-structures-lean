import CodexAIGCNativeChainDualHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-! The integral-safe replacement for field-only exactness of algebraic
duals: a quasi-isomorphism between nonnegative projective chain complexes
is a genuine homotopy equivalence, hence its actual dual is a quasi-isomorphism.
This applies to free singular-chain objects without assuming a field.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial

namespace CodexAIGC.MixedHodge.NativeSingularCochains

theorem projective_dualChainMap_quasiIso {R : Type} [CommRing R]
    {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    [∀ n, Projective (C.X n)] [∀ n, Projective (D.X n)]
    (f : C ⟶ D) [QuasiIso f] : QuasiIso (dualChainMap f) := by
  obtain ⟨e, rfl⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp inferInstance
  exact (dualChainHomotopyEquiv e).quasiIso_inv

theorem simplicial_chain_degree_projective (R : Type) [CommRing R]
    (K : SSet.{0}) (n : ℕ) :
    Projective ((K.chainComplex (ModuleCat.of R R)).X n) := by
  change Projective (∐ fun _ : K _⦋n⦌ => ModuleCat.of R R)
  infer_instance

/-- Actual simplicial chains, including full and cover-small singular
chains, satisfy the projectivity hypothesis over the original ring. -/
theorem simplicial_dualChainMap_quasiIso (R : Type) [CommRing R]
    {K L : SSet.{0}} (f : K ⟶ L)
    [QuasiIso (SSet.chainComplexMap f (ModuleCat.of R R))] :
    QuasiIso (dualChainMap (SSet.chainComplexMap f (ModuleCat.of R R))) := by
  letI (n : ℕ) : Projective ((K.chainComplex (ModuleCat.of R R)).X n) :=
    simplicial_chain_degree_projective R K n
  letI (n : ℕ) : Projective ((L.chainComplex (ModuleCat.of R R)).X n) :=
    simplicial_chain_degree_projective R L n
  exact projective_dualChainMap_quasiIso _

end CodexAIGC.MixedHodge.NativeSingularCochains

#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.projective_dualChainMap_quasiIso
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.simplicial_chain_degree_projective
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.simplicial_dualChainMap_quasiIso
