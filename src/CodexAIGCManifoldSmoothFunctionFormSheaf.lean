import CodexAIGCManifoldSmoothFunctionModule
import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-! The native form restriction maps are linear over restriction of smooth
functions. Their underlying sheaf is the already constructed native form
sheaf; this construction introduces no local lifting or acyclicity axiom. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldFormSmoothFunctionPresheaf (n : ℕ) :
    PresheafOfModules (smoothFunctionRingSheaf (M := M) I).obj where
  obj U := by
    change ModuleCat (SmoothFunction (M := ((unop U : Opens M) : Type)) I)
    exact ModuleCat.of _ (SmoothForm (M := ((unop U : Opens M) : Type)) I n)
  map {U V} f := by
    change ModuleCat.of (SmoothFunction (M := (unop U : Opens M)) I)
      (SmoothForm (M := (unop U : Opens M)) I n) ⟶
      (ModuleCat.restrictScalars ((smoothFunctionRingSheaf I).obj.map f).hom).obj
        (ModuleCat.of (SmoothFunction (M := (unop V : Opens M)) I)
          (SmoothForm (M := (unop V : Opens M)) I n))
    let rmap : SmoothFunction (M := (unop U : Opens M)) I →+*
        SmoothFunction (M := (unop V : Opens M)) I :=
      ((smoothFunctionRingSheaf I).obj.map f).hom
    exact ModuleCat.semilinearMapAddEquiv rmap
      (ModuleCat.of (SmoothFunction (M := (unop U : Opens M)) I)
        (SmoothForm (M := (unop U : Opens M)) I n))
      (ModuleCat.of (SmoothFunction (M := (unop V : Opens M)) I)
        (SmoothForm (M := (unop V : Opens M)) I n))
      { toFun := openFormRestriction I (leOfHom f.unop) n
        map_add' := (openFormRestriction I (leOfHom f.unop) n).map_add
        map_smul' := by
          intro r α
          exact openFormRestriction_function_smul I (leOfHom f.unop) n r α }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro α
    exact openFormRestriction_id I (unop U) n α
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro α
    exact (openFormRestriction_comp I (leOfHom g.unop) (leOfHom f.unop) n α).symm

theorem manifoldFormSmoothFunctionPresheaf_isSheaf (n : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of M))
      (manifoldFormSmoothFunctionPresheaf (M := M) I n).presheaf := by
  apply (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget AddCommGrpCat)).mpr
  change Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of M))
    (manifoldOpenFormPresheaf (M := M) I n ⋙ forget (ModuleCat ℝ))
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat ℝ)) _).mp
    (manifoldOpenFormPresheaf_isSheaf (M := M) I n)

def manifoldFormSmoothFunctionSheaf (n : ℕ) :
    SheafOfModules (smoothFunctionRingSheaf (M := M) I) :=
  ⟨manifoldFormSmoothFunctionPresheaf I n,
    manifoldFormSmoothFunctionPresheaf_isSheaf I n⟩

end CodexAIGC.MixedHodge.ManifoldDifferentialForms






