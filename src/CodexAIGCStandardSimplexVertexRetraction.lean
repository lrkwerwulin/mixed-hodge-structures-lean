import CodexAIGCRecursiveTupleSubdivisionNaturality

/-! Genuine vertex inclusion and an explicit set-theoretic retraction of the
ambient vector space onto the standard simplex. Their native chain maps
compose to identity; subdivision commutes with the actual ambient inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.AffineVertexChains
open SmoothSingular

lemma realTupleChainMap_comp {E F G : Type} (f : E → F) (g : F → G) :
    tupleChainMap ℝ (g ∘ f) = tupleChainMap ℝ f ≫ tupleChainMap ℝ g := by
  dsimp only [tupleChainMap]
  rw [tupleSimplicialMap_comp]
  exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_comp _ _

lemma realTupleChainMap_id (E : Type) : tupleChainMap ℝ (id : E → E) = 𝟙 _ := by
  dsimp only [tupleChainMap]
  rw [tupleSimplicialMap_id]
  exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_id _

def simplexAmbientVertexRetraction (n : ℕ) (x : Fin (n+1) → ℝ) :
    stdSimplex ℝ (Fin (n+1)) := by
  classical
  exact if hx : x ∈ stdSimplex ℝ (Fin (n+1)) then ⟨x,hx⟩ else stdSimplex.vertex 0

lemma simplexAmbientVertexRetraction_coe (n : ℕ)
    (x : stdSimplex ℝ (Fin (n+1))) : simplexAmbientVertexRetraction n x = x := by
  classical
  unfold simplexAmbientVertexRetraction
  split_ifs with hx
  · rfl
  · exact False.elim (hx x.2)

lemma simplexAmbientVertexRetraction_val (n : ℕ) (x : Fin (n+1) → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin (n+1))) :
    (simplexAmbientVertexRetraction n x : Fin (n+1) → ℝ) = x := by
  classical
  simp only [simplexAmbientVertexRetraction,dif_pos hx]
  rfl

lemma simplexAmbientVertexChain_retraction (n : ℕ) :
    tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) ≫
      tupleChainMap ℝ (simplexAmbientVertexRetraction n) = 𝟙 _ := by
  rw [←realTupleChainMap_comp]
  have h : simplexAmbientVertexRetraction n ∘
      (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) = id := by
    funext x
    exact simplexAmbientVertexRetraction_coe n x
  rw [h,realTupleChainMap_id]

lemma simplexVertexSubdivision_ambient_naturality (n : ℕ) :
    simplexVertexSubdivision n ≫
        tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) =
      tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) ≫
        (tupleSubdivision : tupleChain ℝ (E := Fin (n+1) → ℝ) ⟶ _) :=
  recursiveTupleSubdivision_naturality (simplexTupleCenter n)
    (fun _ v => finiteVertexCentroid v) Subtype.val (fun _ _ => rfl)

end CodexAIGC.MixedHodge.AffineVertexChains
