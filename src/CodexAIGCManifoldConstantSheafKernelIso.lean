import CodexAIGCManifoldConstantKernelLocalBijective
import CodexAIGCRealModuleSheafification

/-! The native constant real sheaf is identified with the actual
degree-zero kernel by proved local bijectivity and genuine sheafification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

lemma manifoldConstantPresheafToClosedZero_W :
    (Opens.grothendieckTopology (TopCat.of M)).W
      (manifoldConstantPresheafToClosedZero (M := M) I) :=
  (Opens.grothendieckTopology (TopCat.of M)).W_of_isLocallyBijective _

def manifoldConstantSheafKernelIso :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
      (ModuleCat.of ℝ (ULift ℝ)) ≅
        kernel (manifoldFormSheafDifferential (M := M) I 0) := by
  letI : IsIso ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat ℝ)).map (manifoldConstantPresheafToClosedZero (M := M) I)) :=
    ((Opens.grothendieckTopology (TopCat.of M)).W_iff _).mp
      (manifoldConstantPresheafToClosedZero_W I)
  exact asIso ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat ℝ)).map (manifoldConstantPresheafToClosedZero (M := M) I)) ≪≫
    asIso ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat ℝ)).counit.app (kernel (manifoldFormSheafDifferential I 0)))

def manifoldConstantSheafInclusion :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj
      (ModuleCat.of ℝ (ULift ℝ)) ⟶ manifoldDifferentialFormSheaf (M := M) I 0 :=
  (manifoldConstantSheafKernelIso I).hom ≫ kernel.ι (manifoldFormSheafDifferential I 0)

lemma manifoldConstantSheafInclusion_differential :
    manifoldConstantSheafInclusion (M := M) I ≫ manifoldFormSheafDifferential I 0 = 0 := by
  simp only [manifoldConstantSheafInclusion, Category.assoc, kernel.condition, comp_zero]

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
