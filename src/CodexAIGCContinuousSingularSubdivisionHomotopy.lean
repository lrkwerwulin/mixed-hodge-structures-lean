import CodexAIGCContinuousSingularSubdivisionHomotopyComponents

/-! A genuine native homotopy from identity to continuous singular subdivision,
transported through each simplex's actual realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma continuousSingularSubdivision_zero_from_realization :
    continuousSingularSubdivisionComponent (M := M) 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [continuousSingularSubdivisionComponent_generator]
  dsimp only [continuousSingularSubdivisionGenerator, simplexVertexSubdivision,
    recursiveTupleSubdivision]
  change (vertexTuples (stdSimplex ℝ (Fin 1))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
    recursiveTupleSubdivisionComponent (simplexTupleCenter 0) 0 ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f 0 =
        (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ ≫ 𝟙 _
  rw [recursiveTupleSubdivisionComponent_zero, Category.id_comp,
    continuousSimplexVertexRealization_generator, Category.comp_id]

lemma continuousSingularSubdivisionHomotopyComponent_boundary (n : ℕ) :
    continuousSingularSubdivisionHomotopyComponent (M := M) (n+1) ≫
      (continuousSingularChainComplex (M := M)).d (n+2) (n+1) +
    (continuousSingularChainComplex (M := M)).d (n+1) n ≫
      continuousSingularSubdivisionHomotopyComponent n =
        𝟙 _ - continuousSingularSubdivisionComponent (n+1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have hfirst : (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      continuousSingularSubdivisionHomotopyComponent (n+1) ≫
        (continuousSingularChainComplex (M := M)).d (n+2) (n+1) =
      (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
        recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter (n+1)) (n+1) ≫
          (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+2) (n+1) ≫
            (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
              (ModuleCat.of ℝ ℝ)).f (n+1) := by
    rw [← Category.assoc, continuousSingularSubdivisionHomotopyComponent_generator]
    dsimp only [continuousSingularSubdivisionHomotopyGenerator]
    simp only [Category.assoc]
    have hmap : (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
        (ModuleCat.of ℝ ℝ)).f (n+2) ≫
          (continuousSingularChainComplex (M := M)).d (n+2) (n+1) =
      (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+2) (n+1) ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
          (ModuleCat.of ℝ ℝ)).f (n+1) :=
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
        (ModuleCat.of ℝ ℝ)).comm (n+2) (n+1)
    rw [hmap]
  have hsecond : (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      (continuousSingularChainComplex (M := M)).d (n+1) n ≫
        continuousSingularSubdivisionHomotopyComponent n =
      (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
        (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter (n+1)) n ≫
            (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
              (ModuleCat.of ℝ ℝ)).f (n+1) := by
    simp only [← Category.assoc, SSet.ιChainComplex_d,
       Preadditive.sum_comp,
      Preadditive.zsmul_comp, continuousSingularSubdivisionHomotopyComponent_generator]
    simp only [Category.assoc]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f => ((-1 : ℤ)^i.val) • f)
      (continuousSingularSubdivisionHomotopyGenerator_restrict σ (SimplexCategory.δ i))

  have hc := congrArg (fun f =>
    (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫ f ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
        (ModuleCat.of ℝ ℝ)).f (n+1))
    (recursiveTupleSubdivisionHomotopyComponent_boundary (simplexTupleCenter (n+1)) n)
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.id_comp, Category.assoc] at hc
  simp only [Preadditive.comp_add, Preadditive.comp_sub]
  have hunit : (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) σ ≫
        (𝟙 ((continuousSingularChainComplex (M := M)).X (n+1))) =
      (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ := by
    change (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      𝟙 (((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℝ ℝ)).X (n+1)) = _
    exact Category.comp_id _
  rw [hunit]
  rw [hfirst, hsecond, continuousSingularSubdivisionComponent_generator]
  change _ = (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ -
    (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
      recursiveTupleSubdivisionComponent (simplexTupleCenter (n+1)) (n+1) ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
          (ModuleCat.of ℝ ℝ)).f (n+1)
  rw [← continuousSimplexVertexRealization_generator σ]
  simpa only [Category.assoc] using hc

def continuousSingularSubdivisionHomotopy :
    Homotopy (𝟙 (continuousSingularChainComplex (M := M))) (continuousSingularSubdivision) where
  hom i := Pi.single (i+1) (continuousSingularSubdivisionHomotopyComponent i)
  zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
      simp [continuousSingularSubdivisionHomotopyComponent_zero,
        continuousSingularSubdivision, continuousSingularSubdivision_zero_from_realization (M := M)]
    | succ n =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
      simp only [Pi.single_eq_same, HomologicalComplex.id_f]
      change 𝟙 _ =
        (continuousSingularChainComplex (M := M)).d (n+1) n ≫
          continuousSingularSubdivisionHomotopyComponent n +
        continuousSingularSubdivisionHomotopyComponent (n+1) ≫
          (continuousSingularChainComplex (M := M)).d (n+2) (n+1) +
        continuousSingularSubdivisionComponent (n+1)
      have h := continuousSingularSubdivisionHomotopyComponent_boundary (M := M) n
      simpa only [add_comm
        (continuousSingularSubdivisionHomotopyComponent (n+1) ≫
          (continuousSingularChainComplex (M := M)).d (n+2) (n+1))
        ((continuousSingularChainComplex (M := M)).d (n+1) n ≫
          continuousSingularSubdivisionHomotopyComponent n)] using
        (eq_sub_iff_add_eq.mp h).symm

end CodexAIGC.MixedHodge.ContinuousSingular
