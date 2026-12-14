import CodexAIGCSmoothSingularSubdivisionHomotopyComponents

/-! A genuine native homotopy from identity to smooth singular subdivision,
transported through each simplex's actual realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma smoothSingularSubdivision_zero_from_realization :
    smoothSingularSubdivisionComponent (M := M) I 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [smoothSingularSubdivisionComponent_generator]
  dsimp only [smoothSingularSubdivisionGenerator, simplexVertexSubdivision,
    recursiveTupleSubdivision]
  change (vertexTuples (stdSimplex ℝ (Fin 1))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
    recursiveTupleSubdivisionComponent (simplexTupleCenter 0) 0 ≫
      (SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f 0 =
        (smoothSingularSet (M := M) I).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ ≫ 𝟙 _
  rw [recursiveTupleSubdivisionComponent_zero, Category.id_comp,
    smoothSimplexVertexRealization_generator, Category.comp_id]

lemma smoothSingularSubdivisionHomotopyComponent_boundary (n : ℕ) :
    smoothSingularSubdivisionHomotopyComponent (M := M) I (n+1) ≫
      (smoothSingularChainComplex (M := M) I).d (n+2) (n+1) +
    (smoothSingularChainComplex (M := M) I).d (n+1) n ≫
      smoothSingularSubdivisionHomotopyComponent I n =
        𝟙 _ - smoothSingularSubdivisionComponent I (n+1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have hfirst : (smoothSingularSet (M := M) I).ιChainComplex σ ≫
      smoothSingularSubdivisionHomotopyComponent I (n+1) ≫
        (smoothSingularChainComplex (M := M) I).d (n+2) (n+1) =
      (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
        recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter (n+1)) (n+1) ≫
          (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+2) (n+1) ≫
            (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
              (ModuleCat.of ℝ ℝ)).f (n+1) := by
    rw [← Category.assoc, smoothSingularSubdivisionHomotopyComponent_generator]
    dsimp only [smoothSingularSubdivisionHomotopyGenerator]
    simp only [Category.assoc]
    have hmap : (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
        (ModuleCat.of ℝ ℝ)).f (n+2) ≫
          (smoothSingularChainComplex (M := M) I).d (n+2) (n+1) =
      (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+2) (n+1) ≫
        (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
          (ModuleCat.of ℝ ℝ)).f (n+1) :=
      (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
        (ModuleCat.of ℝ ℝ)).comm (n+2) (n+1)
    rw [hmap]
  have hsecond : (smoothSingularSet (M := M) I).ιChainComplex σ ≫
      (smoothSingularChainComplex (M := M) I).d (n+1) n ≫
        smoothSingularSubdivisionHomotopyComponent I n =
      (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
        (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter (n+1)) n ≫
            (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
              (ModuleCat.of ℝ ℝ)).f (n+1) := by
    simp only [← Category.assoc, SSet.ιChainComplex_d,
      smoothSingularChainComplex_boundary, Preadditive.sum_comp,
      Preadditive.zsmul_comp, smoothSingularSubdivisionHomotopyComponent_generator]
    simp only [Category.assoc]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f => ((-1 : ℤ)^i.val) • f)
      (smoothSingularSubdivisionHomotopyGenerator_restrict I σ (SimplexCategory.δ i))

  have hc := congrArg (fun f =>
    (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫ f ≫
      (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
        (ModuleCat.of ℝ ℝ)).f (n+1))
    (recursiveTupleSubdivisionHomotopyComponent_boundary (simplexTupleCenter (n+1)) n)
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.id_comp, Category.assoc] at hc
  simp only [Preadditive.comp_add, Preadditive.comp_sub]
  have hunit : (smoothSingularSet (M := M) I).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) σ ≫
        (𝟙 ((smoothSingularChainComplex (M := M) I).X (n+1))) =
      (smoothSingularSet (M := M) I).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ := by
    change (smoothSingularSet (M := M) I).ιChainComplex σ ≫
      𝟙 (((smoothSingularSet (M := M) I).chainComplex (ModuleCat.of ℝ ℝ)).X (n+1)) = _
    exact Category.comp_id _
  rw [hunit]
  rw [hfirst, hsecond, smoothSingularSubdivisionComponent_generator]
  change _ = (smoothSingularSet (M := M) I).ιChainComplex σ -
    (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
      recursiveTupleSubdivisionComponent (simplexTupleCenter (n+1)) (n+1) ≫
        (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
          (ModuleCat.of ℝ ℝ)).f (n+1)
  rw [← smoothSimplexVertexRealization_generator σ]
  simpa only [Category.assoc] using hc

def smoothSingularSubdivisionHomotopy :
    Homotopy (𝟙 (smoothSingularChainComplex (M := M) I)) (smoothSingularSubdivision I) where
  hom i := Pi.single (i+1) (smoothSingularSubdivisionHomotopyComponent I i)
  zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
      simp [smoothSingularSubdivisionHomotopyComponent_zero,
        smoothSingularSubdivision, smoothSingularSubdivision_zero_from_realization (M := M) I]
    | succ n =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
      simp only [Pi.single_eq_same, HomologicalComplex.id_f]
      change 𝟙 _ =
        (smoothSingularChainComplex (M := M) I).d (n+1) n ≫
          smoothSingularSubdivisionHomotopyComponent I n +
        smoothSingularSubdivisionHomotopyComponent I (n+1) ≫
          (smoothSingularChainComplex (M := M) I).d (n+2) (n+1) +
        smoothSingularSubdivisionComponent I (n+1)
      have h := smoothSingularSubdivisionHomotopyComponent_boundary (M := M) I n
      simpa only [add_comm
        (smoothSingularSubdivisionHomotopyComponent I (n+1) ≫
          (smoothSingularChainComplex (M := M) I).d (n+2) (n+1))
        ((smoothSingularChainComplex (M := M) I).d (n+1) n ≫
          smoothSingularSubdivisionHomotopyComponent I n)] using
        (eq_sub_iff_add_eq.mp h).symm

end CodexAIGC.MixedHodge.SmoothSingular
