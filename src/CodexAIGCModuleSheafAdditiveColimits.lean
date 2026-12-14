import CodexAIGCReflectiveColimitTransport
import CodexAIGCRealModuleSheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.CategoryTheory.Sites.EpiMono

/-! Forgetting a variable-ring module sheaf to its additive sheaf preserves
finite colimits. The proof uses actual presheaf colimits and sheafification,
so categorical epimorphisms give genuine locally surjective maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopologicalSpace
namespace CodexAIGC.MixedHodge
variable {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)

instance moduleSheafToAdditive_preservesFiniteColimits :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{0} R) where
  preservesFiniteColimits J := by
    intro _ _
    let L : PresheafOfModules.{0} R.obj ⥤ SheafOfModules.{0} R :=
      PresheafOfModules.sheafification (𝟙 R.obj)
    let U : SheafOfModules.{0} R ⥤ PresheafOfModules.{0} R.obj :=
      SheafOfModules.forget R
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
    letI : PreservesFiniteColimits (L ⋙ SheafOfModules.toSheaf.{0} R) :=
      preservesFiniteColimits_of_natIso
        (PresheafOfModules.sheafificationCompToSheaf.{0} (𝟙 R.obj)).symm
    refine ⟨fun {F} => ?_⟩
    exact preservesColimit_of_reflective_composite L U adj
      (SheafOfModules.toSheaf.{0} R) F

instance moduleSheafToAdditive_preservesEpis :
    (SheafOfModules.toSheaf.{0} R).PreservesEpimorphisms := inferInstance

instance moduleSheaf_epi_locallySurjective {A B : SheafOfModules.{0} R}
    (f : A ⟶ B) [Epi f] :
    Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf.{0} R).map f) :=
  (Sheaf.isLocallySurjective_iff_epi' _ _).mpr inferInstance

end CodexAIGC.MixedHodge
