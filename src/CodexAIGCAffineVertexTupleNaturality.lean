import CodexAIGCAffineVertexConeBoundary

/-! Every vertex function induces an actual simplicial map of tuple nerves.
Its native free-chain map commutes with the actual cone on generators and
therefore on all chains. No affine or subdivision compatibility is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Simplicial Opposite
namespace CodexAIGC.MixedHodge.AffineVertexChains
universe u
variable {E F : Type u}

def tupleSimplicialMap (f : E → F) : vertexTuples E ⟶ vertexTuples F where
  app _ := ↾fun v => f ∘ v
  naturality _ _ _ := rfl

lemma tupleSimplicialMap_id : tupleSimplicialMap (id : E → E) = 𝟙 _ := by
  ext a v
  rfl

lemma tupleSimplicialMap_comp {G : Type u} (f : E → F) (g : F → G) :
    tupleSimplicialMap (g ∘ f) = tupleSimplicialMap f ≫ tupleSimplicialMap g := rfl

lemma tupleCone_map (f : E → F) (a : E) (n : ℕ) (v : Fin (n+1) → E) :
    f ∘ tupleCone a n v = tupleCone (f a) n (f ∘ v) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [Function.comp_apply, tupleCone_zero]
  | succ i => simp only [Function.comp_apply, tupleCone_succ]

variable (R : Type u) [Ring R]

def tupleChainMap (f : E → F) : tupleChain R (E := E) ⟶ tupleChain R (E := F) :=
  SSet.chainComplexMap (tupleSimplicialMap f) (ModuleCat.of R R)

lemma tupleChainMap_generator (f : E → F) (n : ℕ) (v : Fin (n+1) → E) :
    (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
      (tupleChainMap R f).f n =
    (vertexTuples F).ιChainComplex (R := ModuleCat.of R R) (f ∘ v) :=
  SSet.ι_chainComplexMap_f (vertexTuples E) (vertexTuples F)
    (tupleSimplicialMap f) (ModuleCat.of R R) v

lemma tupleConeLinear_naturality (f : E → F) (a : E) (n : ℕ) :
    tupleConeLinear R a n ≫ (tupleChainMap R f).f (n+1) =
      (tupleChainMap R f).f n ≫ tupleConeLinear R (f a) n := by
  apply SSet.chainComplex_hom_ext
  intro v
  rw [← Category.assoc, tupleConeLinear_generator,
    tupleChainMap_generator, ← Category.assoc, tupleChainMap_generator,
    tupleConeLinear_generator, tupleCone_map]

end CodexAIGC.MixedHodge.AffineVertexChains

