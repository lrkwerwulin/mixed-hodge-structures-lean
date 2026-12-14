import CodexAIGCComplexSmoothPresheafResolution
import CodexAIGCManifoldComplexDeRhamRealification
import CodexAIGCManifoldOpenDifferentialFormSheaf
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace CodexAIGC.ComplexSmoothSheaf
open CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def restricted (p : ℕ) : TopCat.Presheaf (ModuleCat.{0} ℝ) (TopCat.of M) :=
  ComplexSmoothPresheafResolution.presheaf (M := M) I p ⋙
    ModuleCat.restrictScalars (algebraMap ℝ ℂ)

def partsTerm (p : ℕ) (U : Opens M) :
    (restricted I p).obj (op U) ≃ₗ[ℝ]
      SmoothForm (M := U) I p × SmoothForm (M := U) I p :=
  (complexDeRhamRealificationTerm (M := U) I p).trans (complexFormPartsEquiv I p)

def re (p : ℕ) : restricted (M := M) I p ⟶ manifoldOpenFormPresheaf I p where
  app U := ModuleCat.ofHom ((LinearMap.fst ℝ _ _).comp (partsTerm I p U.unop).toLinearMap)
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact congrArg Prod.fst (complexPullback_parts I I
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop)) a)

def im (p : ℕ) : restricted (M := M) I p ⟶ manifoldOpenFormPresheaf I p where
  app U := ModuleCat.ofHom ((LinearMap.snd ℝ _ _).comp (partsTerm I p U.unop).toLinearMap)
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact congrArg Prod.snd (complexPullback_parts I I
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop)) a)

def partsCone (p : ℕ) : BinaryFan (manifoldOpenFormPresheaf (M := M) I p)
    (manifoldOpenFormPresheaf I p) := BinaryFan.mk (re I p) (im I p)

def partsCone_isLimit (p : ℕ) : IsLimit (partsCone (M := M) I p) := by
  apply evaluationJointlyReflectsLimits
  intro U
  refine (isLimitMapConeBinaryFanEquiv
    ((evaluation (Opens (TopCat.of M))ᵒᵖ (ModuleCat ℝ)).obj U) (re I p) (im I p)).symm ?_
  change IsLimit (BinaryFan.mk ((re I p).app U) ((im I p).app U))
  let A := ModuleCat.of ℝ (SmoothForm (M := U.unop) I p)
  apply IsLimit.ofIsoLimit (ModuleCat.binaryProductLimitCone A A).isLimit
  refine Cone.ext (partsTerm I p U.unop).symm.toModuleIso ?_
  rintro ⟨⟨⟩⟩
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
  · exact congrArg Prod.fst ((partsTerm I p U.unop).apply_symm_apply a).symm
  · exact congrArg Prod.snd ((partsTerm I p U.unop).apply_symm_apply a).symm

theorem restricted_isSheaf (p : ℕ) : (restricted (M := M) I p).IsSheaf := by
  apply TopCat.isSheaf_of_isLimit
    (pair (manifoldOpenFormPresheaf (M := M) I p) (manifoldOpenFormPresheaf I p))
    (fun j => ?_) (partsCone_isLimit I p)
  rcases j with ⟨⟨⟩⟩
  all_goals exact manifoldOpenFormPresheaf_isSheaf I p

theorem isSheaf (p : ℕ) : TopCat.Presheaf.IsSheaf
    (ComplexSmoothPresheafResolution.presheaf (M := M) I p) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp
    (ModuleCat.restrictScalars (algebraMap ℝ ℂ)) _).2
  exact restricted_isSheaf I p

end CodexAIGC.ComplexSmoothSheaf
