import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-! Boundary identities of a genuine extra degeneracy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {C : Type*} [Category C] [Preadditive C]
  {X : SimplicialObject.Augmented C}

/-- Positive-degree cone identity, derived from the simplicial face identities. -/
theorem extraDegeneracy_cone_boundary
    (ed : SimplicialObject.Augmented.ExtraDegeneracy X) (n : ℕ) :
    ed.s (n+1) ≫ AlternatingFaceMapComplex.objD X.left (n+1) +
      AlternatingFaceMapComplex.objD X.left n ≫ ed.s n = 𝟙 _ := by
  simp [AlternatingFaceMapComplex.objD,
    Fin.sum_univ_succ (n := n+2), Preadditive.comp_sum, Preadditive.sum_comp,
    ed.s_comp_δ₀, ed.s_comp_δ, pow_succ]

/-- Degree zero retains the actual augmentation and its chosen section. -/
theorem extraDegeneracy_cone_boundary_zero
    (ed : SimplicialObject.Augmented.ExtraDegeneracy X) :
    ed.s 0 ≫ AlternatingFaceMapComplex.objD X.left 0 +
      (dsimp% X.hom.app (Opposite.op ⦋0⦌) ≫ ed.s') = 𝟙 _ := by
  simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_succ,
    ed.s_comp_δ₀, ed.s₀_comp_δ₁]

end CodexAIGC.MixedHodge.AffineVertexChains
