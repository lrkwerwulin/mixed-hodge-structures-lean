import CodexAIGCNativeChainDualHomotopy
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Genuine unnormalized singular cochains on totally disconnected
spaces have no positive cohomology. This uses the actual alternating
constant chain model and its native homotopy equivalence to single zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R]

lemma dualSingle_zero_exactAt (V : ModuleCat.{0} R) (n : ℕ) (hn : n ≠ 0) :
    (dualChainCochainComplex ((ChainComplex.single₀ (ModuleCat.{0} R)).obj V)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff]
  apply ShortComplex.exact_of_isZero_X₂
  change IsZero ((moduleDualFunctor R).obj
    (op (((ChainComplex.single₀ (ModuleCat.{0} R)).obj V).X n)))
  exact (moduleDualFunctor R).map_isZero
    (isZero_single_obj_X (.down ℕ) 0 V n hn).op

def totallyDisconnectedSingularChainHomotopyEquiv
    (V : ModuleCat.{0} R) (X : TopCat.{0}) [TotallyDisconnectedSpace X] :
    HomotopyEquiv
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj V).obj X)
      ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (∐ fun _ : X => V)) :=
  (HomotopyEquiv.ofIso
    (AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
      (ModuleCat.{0} R) V X)).trans
        (ChainComplex.alternatingConstHomotopyEquiv (∐ fun _ : X => V))

lemma totallyDisconnectedSingularCochain_isZero_homology
    (V : ModuleCat.{0} R) (X : TopCat.{0}) [TotallyDisconnectedSpace X]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((dualChainCochainComplex
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj V).obj X)).homology n) := by
  let e := dualChainHomotopyEquiv (totallyDisconnectedSingularChainHomotopyEquiv V X)
  exact (dualSingle_zero_exactAt (∐ fun _ : X => V) n hn).isZero_homology.of_iso
    (e.toHomologyIso n)

lemma totallyDisconnectedSingularCochain_exactAt
    (V : ModuleCat.{0} R) (X : TopCat.{0}) [TotallyDisconnectedSpace X]
    (n : ℕ) (hn : n ≠ 0) :
    (dualChainCochainComplex
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj V).obj X)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact totallyDisconnectedSingularCochain_isZero_homology V X n hn

end CodexAIGC.MixedHodge.NativeSingularCochains
