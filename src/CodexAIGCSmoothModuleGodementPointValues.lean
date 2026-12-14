import CodexAIGCSmoothModuleGodementRealSections

/-! The canonical Godement comparison has the actual stalk-coordinate
formula on every open neighborhood. This isolates the skyscraper casts
from the subsequent product comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma smoothGodementPointMap_app
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    (U : Opens M) (x : M) (hx : x ∈ U) :
    (smoothGodementPointMap I A x).hom.app (op U) ≫
      eqToHom (if_pos hx) =
        ConcreteCategory.ofHom (C := ModuleCat.{0} ℝ)
          (smoothGodementPointEvaluation I A U x hx) ≫
            (smoothModuleRealStalkIso I A x).inv := by
  simp only [smoothGodementPointMap, Adjunction.homEquiv_unit]
  rw [TopCat.Sheaf.comp_app]
  simp only [stalkSkyscraperSheafAdjunction,
    StalkSkyscraperPresheafAdjunctionAuxs.unit,
    StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf, skyscraperSheafFunctor,
    skyscraperPresheafFunctor, SkyscraperPresheafFunctor.map',
    skyscraperPresheaf, hx, ↓reduceDIte, Category.id_comp,
    Category.assoc]
  dsimp only [ObjectProperty.homMk, Functor.id_obj]
  simp only [hx, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact colimit.ι_desc (smoothGodementPointCocone I A x)
    (op (⟨U,hx⟩ : OpenNhds (X := TopCat.of M) x))

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
