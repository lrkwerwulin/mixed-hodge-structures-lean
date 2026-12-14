import CodexAIGCNativeTotallyDisconnectedSingularCochains
import CodexAIGCSmoothSingularPointIntegration
import CodexAIGCSmoothSingularMapCochains

/-! Actual constant smooth singular maps factor through the genuine
singular simplicial set of a point. Their positive cohomology maps
vanish by the proved unnormalized point cochain calculation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory HomologicalComplex Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def pointSingularCollapse : smoothSingularSet (M := M) I ⟶
    TopCat.toSSet.obj (TopCat.of Unit) :=
  smoothSingularInclusion I ≫
    TopCat.toSSet.map (TopCat.ofHom ⟨fun _ : M => (),continuous_const⟩)

def pointSingularEmbedding (x : M) :
    TopCat.toSSet.obj (TopCat.of Unit) ⟶ smoothSingularSet (M := M) I where
  app a := ↾fun σ =>
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨fun _ : Unit => x,continuous_const⟩)).app a σ,
      ⟨constantExtendedSimplex I a.unop.len x,by
        apply (TopCat.toSSetObjEquiv (TopCat.of M) a).injective
        ext u
        rfl⟩⟩
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((TopCat.toSSet.map
        (TopCat.ofHom ⟨fun _ : Unit => x,continuous_const⟩)).naturality f) σ

lemma pointSingular_constant_factor (x : M) :
    pointSingularCollapse (M := M) I ≫ pointSingularEmbedding I x =
      smoothSingularMap I I (fun _ => x) contMDiff_const := by
  ext a σ
  apply Subtype.ext
  rfl

def pointSingularChainCollapse : smoothSingularChainComplex (M := M) I ⟶
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of Unit)) :=
  SSet.chainComplexMap (pointSingularCollapse I) (ModuleCat.of ℝ ℝ)

def pointSingularChainEmbedding (x : M) :
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of Unit)) ⟶ smoothSingularChainComplex (M := M) I :=
  SSet.chainComplexMap (pointSingularEmbedding I x) (ModuleCat.of ℝ ℝ)

lemma pointSingularChain_constant_factor (x : M) :
    smoothSingularChainMap I I (fun _ : M => x) contMDiff_const =
      pointSingularChainCollapse I ≫ pointSingularChainEmbedding I x := by
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map
      (smoothSingularMap I I (fun _ => x) contMDiff_const) = _
  rw [←pointSingular_constant_factor]
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj
    (ModuleCat.of ℝ ℝ)).map_comp _ _

def pointSingularCochainEmbedding (x : M) :
    smoothSingularCochainComplex (M := M) I ⟶ continuousSingularCochainComplex (M := Unit) :=
  dualChainMap (pointSingularChainEmbedding I x)

def pointSingularCochainCollapse :
    continuousSingularCochainComplex (M := Unit) ⟶ smoothSingularCochainComplex (M := M) I :=
  dualChainMap (pointSingularChainCollapse I)

lemma pointSingularCochain_constant_factor (x : M) :
    smoothSingularCochainPullback I I (fun _ : M => x) contMDiff_const =
      pointSingularCochainEmbedding I x ≫ pointSingularCochainCollapse I := by
  unfold smoothSingularCochainPullback
  rw [pointSingularChain_constant_factor,dualChainMap_comp]
  rfl

lemma smoothSingularConstantCochain_homologyMap_zero (x : M) (n : ℕ) (hn : n ≠ 0) :
    homologyMap (smoothSingularCochainPullback I I (fun _ : M => x) contMDiff_const) n = 0 := by
  rw [pointSingularCochain_constant_factor,homologyMap_comp]
  have hz : CategoryTheory.Limits.IsZero
      ((continuousSingularCochainComplex (M := Unit)).homology n) :=
    totallyDisconnectedSingularCochain_isZero_homology (ModuleCat.of ℝ ℝ) (TopCat.of Unit) n hn
  rw [hz.eq_of_tgt (homologyMap (pointSingularCochainEmbedding I x) n) 0]
  simp

end CodexAIGC.MixedHodge.SmoothSingular
