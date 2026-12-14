import CodexAIGCNativeSimplicialChainSupport
import CodexAIGCRecursiveTupleSubdivisionHomotopyComponents

/-! Actual tuple support spans are preserved by faces and cones. These
lemmas use native alternating-face and cone generator identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial BigOperators
open CategoryTheory
namespace CodexAIGC.MixedHodge.AffineVertexChains
open NativeSimplicialChainSupport
variable {E : Type}

def tupleSupport (A : Set E) (n : ℕ) : Submodule ℝ ((tupleChain ℝ (E := E)).X n) :=
  chainSupport ℝ (vertexTuples E) n {v | ∀ i, v i ∈ A}

lemma tupleSupport_generator {A : Set E} (n : ℕ) (v : Fin (n+1) → E)
    (hv : ∀ i, v i ∈ A) : generator ℝ (vertexTuples E) n v ∈ tupleSupport A n :=
  generator_mem ℝ (vertexTuples E) n hv

lemma tupleCone_support {A : Set E} {a : E} (ha : a ∈ A) (n : ℕ) :
    ∀ x ∈ tupleSupport A n, (tupleConeLinear ℝ a n) x ∈ tupleSupport A (n+1) := by
  apply linearMap_preserves_support ℝ (vertexTuples E) n
    (tupleConeLinear ℝ a n).hom _ _
  intro v hv
  have he := congrArg (fun f => f.hom 1) (tupleConeLinear_generator ℝ a n v)
  change (tupleConeLinear ℝ a n) (generator ℝ (vertexTuples E) n v) =
    generator ℝ (vertexTuples E) (n+1) (tupleCone a n v) at he
  rw [he]
  exact tupleSupport_generator _ _ (tupleCone_vertices_mem ha n v hv)

lemma tupleBoundary_generator_support {A : Set E} (n : ℕ)
    (v : Fin (n+2) → E) (hv : ∀ i, v i ∈ A) :
    ((tupleChain ℝ (E := E)).d (n+1) n)
      (generator ℝ (vertexTuples E) (n+1) v) ∈ tupleSupport A n := by
  have he := congrArg (fun f => f.hom 1)
    (SSet.ιChainComplex_d (vertexTuples E) (ModuleCat.of ℝ ℝ) v)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at he
  have hs : (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
      generator ℝ (vertexTuples E) n ((vertexTuples E).δ i v)) ∈ tupleSupport A n := by
    apply (tupleSupport A n).sum_mem
    intro i hi
    apply (tupleSupport A n).toAddSubgroup.zsmul_mem
    apply tupleSupport_generator
    intro j
    exact hv (i.succAbove j)
  exact he.symm ▸ hs

lemma tupleBoundary_support (A : Set E) (n : ℕ) :
    ∀ x ∈ tupleSupport A (n+1), ((tupleChain ℝ (E := E)).d (n+1) n) x ∈
      tupleSupport A n := by
  apply linearMap_preserves_support ℝ (vertexTuples E) (n+1)
    ((tupleChain ℝ (E := E)).d (n+1) n).hom _ _
  exact tupleBoundary_generator_support n

end CodexAIGC.MixedHodge.AffineVertexChains

