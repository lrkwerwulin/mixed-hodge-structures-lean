import CodexAIGCRingContinuousHomotopyComponents

/-! A genuine native homotopy from identity to continuous singular subdivision,
transported through each simplex's actual realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open AffineVertexChains SmoothSingular ContinuousSingular RingAffineVertexChains
variable (R : Type) [Ring R] {M : Type} [TopologicalSpace M]

lemma ringContinuousSimplexVertexRealization_generator {n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f n =
        (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of R R) σ := by
  rw [SSet.ι_chainComplexMap_f,continuousSimplexVertexRealization_vertices]

lemma continuousSingularSubdivision_zero_from_realization :
    continuousSingularSubdivisionComponent R (M := M) 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [continuousSingularSubdivisionComponent_generator R]
  dsimp only [continuousSingularSubdivisionGenerator, RingAffineVertexChains.simplexVertexSubdivision,
    RingAffineVertexChains.recursiveTupleSubdivision]
  change (vertexTuples (stdSimplex ℝ (Fin 1))).ιChainComplex
      (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫
    recursiveTupleSubdivisionComponent R (simplexTupleCenter 0) 0 ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f 0 =
        (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of R R) σ ≫ 𝟙 _
  rw [recursiveTupleSubdivisionComponent_zero R, Category.id_comp,
    ringContinuousSimplexVertexRealization_generator R, Category.comp_id]

lemma continuousSingularSubdivisionHomotopyComponent_boundary (n : ℕ) :
    continuousSingularSubdivisionHomotopyComponent R (M := M) (n+1) ≫
      (continuousSingularChainComplex R (M := M)).d (n+2) (n+1) +
    (continuousSingularChainComplex R (M := M)).d (n+1) n ≫
      continuousSingularSubdivisionHomotopyComponent R n =
        𝟙 _ - continuousSingularSubdivisionComponent R (n+1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have hfirst : (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      continuousSingularSubdivisionHomotopyComponent R (n+1) ≫
        (continuousSingularChainComplex R (M := M)).d (n+2) (n+1) =
      (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
          (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫
        recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter (n+1)) (n+1) ≫
          (tupleChain R (E := stdSimplex ℝ (Fin (n+2)))).d (n+2) (n+1) ≫
            (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
              (ModuleCat.of R R)).f (n+1) := by
    rw [← Category.assoc, continuousSingularSubdivisionHomotopyComponent_generator R]
    dsimp only [continuousSingularSubdivisionHomotopyGenerator]
    simp only [Category.assoc]
    have hmap : (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
        (ModuleCat.of R R)).f (n+2) ≫
          (continuousSingularChainComplex R (M := M)).d (n+2) (n+1) =
      (tupleChain R (E := stdSimplex ℝ (Fin (n+2)))).d (n+2) (n+1) ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
          (ModuleCat.of R R)).f (n+1) :=
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
        (ModuleCat.of R R)).comm (n+2) (n+1)
    rw [hmap]
  have hsecond : (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      (continuousSingularChainComplex R (M := M)).d (n+1) n ≫
        continuousSingularSubdivisionHomotopyComponent R n =
      (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
          (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫
        (tupleChain R (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter (n+1)) n ≫
            (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
              (ModuleCat.of R R)).f (n+1) := by
    simp only [← Category.assoc, SSet.ιChainComplex_d,
       Preadditive.sum_comp,
      Preadditive.zsmul_comp, continuousSingularSubdivisionHomotopyComponent_generator R]
    simp only [Category.assoc]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun f => ((-1 : ℤ)^i.val) • f)
      (continuousSingularSubdivisionHomotopyGenerator_restrict R σ (SimplexCategory.δ i))

  have hc := congrArg (fun f =>
    (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
        (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫ f ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
        (ModuleCat.of R R)).f (n+1))
    (recursiveTupleSubdivisionHomotopyComponent_boundary R (simplexTupleCenter (n+1)) n)
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.id_comp, Category.assoc] at hc
  simp only [Preadditive.comp_add, Preadditive.comp_sub]
  have hunit : (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
      (R := ModuleCat.of R R) σ ≫
        (𝟙 ((continuousSingularChainComplex R (M := M)).X (n+1))) =
      (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of R R) σ := by
    change (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      𝟙 (((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of R R)).X (n+1)) = _
    exact Category.comp_id _
  rw [hunit]
  rw [hfirst, hsecond, continuousSingularSubdivisionComponent_generator R]
  change _ = (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ -
    (vertexTuples (stdSimplex ℝ (Fin (n+2)))).ιChainComplex
        (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫
      recursiveTupleSubdivisionComponent R (simplexTupleCenter (n+1)) (n+1) ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
          (ModuleCat.of R R)).f (n+1)
  rw [← ringContinuousSimplexVertexRealization_generator R σ]
  simpa only [Category.assoc] using hc

def continuousSingularSubdivisionHomotopy :
    Homotopy (𝟙 (continuousSingularChainComplex R (M := M))) (continuousSingularSubdivision R) where
  hom i := Pi.single (i+1) (continuousSingularSubdivisionHomotopyComponent R i)
  zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
      simp [continuousSingularSubdivisionHomotopyComponent_zero R,
        continuousSingularSubdivision, continuousSingularSubdivision_zero_from_realization R (M := M)]
    | succ n =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
      simp only [Pi.single_eq_same, HomologicalComplex.id_f]
      change 𝟙 _ =
        (continuousSingularChainComplex R (M := M)).d (n+1) n ≫
          continuousSingularSubdivisionHomotopyComponent R n +
        continuousSingularSubdivisionHomotopyComponent R (n+1) ≫
          (continuousSingularChainComplex R (M := M)).d (n+2) (n+1) +
        continuousSingularSubdivisionComponent R (n+1)
      have h := continuousSingularSubdivisionHomotopyComponent_boundary R (M := M) n
      simpa only [add_comm
        (continuousSingularSubdivisionHomotopyComponent R (n+1) ≫
          (continuousSingularChainComplex R (M := M)).d (n+2) (n+1))
        ((continuousSingularChainComplex R (M := M)).d (n+1) n ≫
          continuousSingularSubdivisionHomotopyComponent R n)] using
        (eq_sub_iff_add_eq.mp h).symm

end CodexAIGC.MixedHodge.RingContinuousSingular
