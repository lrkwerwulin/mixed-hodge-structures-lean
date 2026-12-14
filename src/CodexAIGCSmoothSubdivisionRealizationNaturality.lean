import CodexAIGCSimplexVertexRealizationAffineComposition
import CodexAIGCSmoothSingularSubdivisionChainMap
import CodexAIGCSimplexVertexRealizationIdentity

/-! Actual smooth subdivision intertwines with native standard-simplex
vertex realization on every chain term, proved from affine naturality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

lemma smoothSingularSubdivisionGenerator_affine {m n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    smoothSingularSubdivisionGenerator I
        ((smoothSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) =
      (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) v ≫
        (simplexVertexSubdivision n).f m ≫
          (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
            (ModuleCat.of ℝ ℝ)).f m := by
  have hr : SSet.chainComplexMap
      (smoothSimplexVertexRealization
        ((smoothSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v))
        (ModuleCat.of ℝ ℝ) =
      tupleChainMap ℝ (barycentricSimplexMap v) ≫
        SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ) := by
    rw [smoothSimplexVertexRealization_affine]
    exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_comp _ _
  have hn := congrArg (fun a => a.f m) (simplexVertexSubdivision_barycentric_naturality v)
  simp only [HomologicalComplex.comp_f] at hn
  dsimp only [smoothSingularSubdivisionGenerator]
  rw [hr,HomologicalComplex.comp_f]
  rw [←Category.assoc ((simplexVertexSubdivision m).f m)
    ((tupleChainMap ℝ (barycentricSimplexMap v)).f m) _,hn]
  simp only [Category.assoc]
  rw [←Category.assoc ((vertexTuples (stdSimplex ℝ (Fin (m+1)))).ιChainComplex
    (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i))
    ((tupleChainMap ℝ (barycentricSimplexMap v)).f m) _,tupleChainMap_generator]
  have hv : barycentricSimplexMap v ∘ (fun i => stdSimplex.vertex i) = v := by
    funext i
    exact barycentricSimplexMap_vertex v i
  rw [hv]

lemma smoothSingularSubdivision_realization {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) (m : ℕ) :
    (simplexVertexSubdivision n).f m ≫
        (SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m =
      (SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m ≫
        smoothSingularSubdivisionComponent I m := by
  apply SSet.chainComplex_hom_ext
  intro v
  calc
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) v ≫
      ((simplexVertexSubdivision n).f m ≫
        (SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m) =
      smoothSingularSubdivisionGenerator I
        ((smoothSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) :=
          (smoothSingularSubdivisionGenerator_affine σ v).symm
    _ = (smoothSingularSet (M := M) I).ιChainComplex
      ((smoothSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) ≫
        smoothSingularSubdivisionComponent I m :=
          (smoothSingularSubdivisionComponent_generator I _).symm
    _ = (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) v ≫
      ((SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m ≫
        smoothSingularSubdivisionComponent I m) := by
          rw [←Category.assoc,SSet.ι_chainComplexMap_f]

end CodexAIGC.MixedHodge.SmoothSingular
