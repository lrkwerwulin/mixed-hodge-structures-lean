import CodexAIGCSmoothContinuousConstantCoefficients
import CodexAIGCSmoothSingularSheafAugmentation
import CodexAIGCSmoothSingularIntegrationZeroComparison

/-! Compatibility of the original constant de Rham/integration augmentation
with restriction from continuous to smooth singular cochains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Simplicial
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains ContinuousSingular ManifoldDifferentialForms NativeModuleSheaves
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

lemma constantIntegration_generator (U : Opens M) (c : ULift ℝ)
    (σ : (smoothSingularSet (M := U) I).obj (op (SimplexCategory.mk 0))) :
    smoothCochainSimplexEvaluation I σ (((integrationCochainMap (M := U) I).f 0)
        (manifoldConstantZeroSection I U c)) = c.down := by
  rw [integrationCochainMap_generator]
  rw [smoothSingularCubeIntegral_zero]
  exact manifoldConstantZeroSection_value I U c (smoothSingularVertex σ 0)

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma continuousConstantRestriction_generator (U : Opens M) (c : ULift ℝ)
    (σ : (smoothSingularSet (M := U) I).obj (op (SimplexCategory.mk 0))) :
    smoothCochainSimplexEvaluation I σ (((smoothSingularCochainRestriction (M := U) I).f 0)
        (continuousConstantZeroCochain ℝ (TopCat.of U) c.down)) = c.down := by
  change c.down • (continuousChainAugmentation ℝ (TopCat.of U))
    (((smoothSingularChainComparison (M := U) I).f 0)
      (simplexGenerator (smoothSingularSet I) 0 σ)) = _
  have h := congrArg (fun f => f.hom (1 : ℝ))
    (smoothSingularChainComparison_generator I σ)
  change ((smoothSingularChainComparison (M := U) I).f 0)
    (simplexGenerator (smoothSingularSet I) 0 σ) =
      simplexGenerator (TopCat.toSSet.obj (TopCat.of U)) 0 σ.1 at h
  rw [h]
  have ha := congrArg (fun f => f.hom (1 : ℝ))
    (continuousChainAugmentation_generator ℝ (TopCat.of U) σ.1)
  change (continuousChainAugmentation ℝ (TopCat.of U))
    (simplexGenerator (TopCat.toSSet.obj (TopCat.of U)) 0 σ.1) = 1 at ha
  rw [ha]
  simp

lemma constantIntegration_restriction (U : Opens M) (c : ULift ℝ) :
    ((integrationCochainMap (M := U) I).f 0) (manifoldConstantZeroSection I U c) =
      ((smoothSingularCochainRestriction (M := U) I).f 0)
        (continuousConstantZeroCochain ℝ (TopCat.of U) c.down) := by
  apply simplicialCochain_ext
  intro σ
  exact (constantIntegration_generator I U c σ).trans
    (continuousConstantRestriction_generator I U c σ).symm

lemma constantIntegration_presheaf_square :
    manifoldConstantPresheafToZeroForm (M := M) I ≫
      (integrationPresheafCochainMap I).f 0 =
    (Functor.const (Opens M)ᵒᵖ).map liftedRealCoefficientIso.hom ≫
      continuousConstantPresheafAugmentation ℝ ≫
        (smoothContinuousPresheafComparison I).f 0 := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro c
  exact constantIntegration_restriction I (unop U) c

lemma constantSheafInclusion_sheafification_square :
    manifoldConstantSheafInclusion (M := M) I ≫
      (sheafificationIso (manifoldDifferentialFormSheaf I 0)).hom =
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).map
      (manifoldConstantPresheafToZeroForm I) := by
  let L := presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)
  let A := sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat ℝ)
  have hn := A.counit.naturality (kernel.ι (manifoldFormSheafDifferential I 0))
  change L.map (kernel.ι (manifoldFormSheafDifferential I 0)).hom ≫
    A.counit.app (manifoldDifferentialFormSheaf I 0) =
    A.counit.app (kernel (manifoldFormSheafDifferential I 0)) ≫
      kernel.ι (manifoldFormSheafDifferential I 0) at hn
  have hf := manifoldConstantPresheafToClosedZero_fac (M := M) I
  unfold manifoldConstantSheafInclusion manifoldConstantSheafKernelIso
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  erw [← Category.assoc _ (kernel.ι _) _, ← hn]
  simp only [Category.assoc]
  have hc : A.counit.app (manifoldDifferentialFormSheaf I 0) ≫
      (sheafificationIso (manifoldDifferentialFormSheaf I 0)).hom = 𝟙 _ := by
    apply CategoryTheory.Sheaf.hom_ext
    change (A.counit.app (manifoldDifferentialFormSheaf (M := M) I 0)).hom ≫
      toSheafify (Opens.grothendieckTopology (TopCat.of M))
        (manifoldDifferentialFormSheaf (M := M) I 0).obj = 𝟙 _
    rw [show A = sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat ℝ) from rfl, sheafificationAdjunction_counit_app_val]
    exact sheafifyLift_id_toSheafify (manifoldDifferentialFormSheaf (M := M) I 0).property
  erw [hc, Category.comp_id]
  rw [← L.map_comp, hf]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma smoothContinuous_constantAugmentation_square :
    (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M))).map
        (liftedRealConstantSheafIso M).hom ≫
      continuousConstantSheafAugmentation ℝ M ≫ smoothContinuousSheafComparison I =
    manifoldConstantSmoothSingularAugmentation (M := M) I := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (((CochainComplex.single₀ _).map (liftedRealConstantSheafIso M).hom ≫
    continuousConstantSheafAugmentation ℝ M ≫ smoothContinuousSheafComparison I).f 0) =
    (manifoldConstantSmoothSingularAugmentation I).f 0
  simp only [HomologicalComplex.comp_f,
    manifoldConstantSmoothSingularAugmentation, manifoldConstantDeRhamAugmentation,
    nativeKernelAugmentation_zero, nativeManifoldIntegrationSheafMap,
    manifoldFormSheafificationComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  conv_rhs => rw [← Category.assoc, constantSheafInclusion_sheafification_square]
  change _ = (presheafToSheaf _ (ModuleCat ℝ)).map _ ≫
    (presheafToSheaf _ (ModuleCat ℝ)).map _
  rw [← Functor.map_comp, constantIntegration_presheaf_square]
  simp only [Functor.map_comp]
  rw [CochainComplex.single₀_map_f_zero]
  rfl

end CodexAIGC.MixedHodge.SmoothSingular

