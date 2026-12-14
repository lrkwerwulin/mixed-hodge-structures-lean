import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.ReflectorCokernelComparison
variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    (L : A ⥤ B) (F : B ⥤ A) [L.Additive] [F.Additive] (adj : L ⊣ F) [F.Full] [F.Faithful]

theorem isIso {X Y H : B} (f : X ⟶ Y) (p : Y ⟶ H) (w : f ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p w))
    (P : A) (r : F.obj Y ⟶ P) (wr : F.map f ≫ r = 0)
    (hr : IsColimit (CokernelCofork.ofπ r wr))
    (α : P ⟶ F.obj H) (normalized : r ≫ α = F.map p) :
    IsIso ((adj.homEquiv P H).symm α) := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  let e : F ⋙ L ≅ 𝟭 B := asIso adj.counit
  letI : PreservesColimitsOfShape WalkingParallelPair (F ⋙ L) :=
    preservesColimitsOfShape_of_natIso e.symm
  let h₁ := isColimitCoforkMapOfIsColimit' L wr hr
  let h₂ := isColimitCoforkMapOfIsColimit' (F ⋙ L) w hp
  let d := CokernelCofork.mapIsoOfIsColimit h₁ h₂ (Iso.refl _)
  have hd : L.map r ≫ d.hom = L.map (F.map p) := by
    have hh := CokernelCofork.π_mapOfIsColimit h₁
      (CokernelCofork.ofπ (L.map (F.map p)) (by
        rw [← L.map_comp,← F.map_comp,w,F.map_zero,L.map_zero])) (𝟙 _)
    change L.map r ≫ d.hom = (𝟙 _) ≫ L.map (F.map p) at hh
    simpa only [Category.id_comp] using hh
  have hα : L.map r ≫ L.map α = L.map (F.map p) := by
    rw [← L.map_comp,normalized]
  have heq : L.map α = d.hom := Cofork.IsColimit.hom_ext h₁ (hα.trans hd.symm)
  letI : IsIso (L.map α) := by rw [heq]; infer_instance
  rw [adj.homEquiv_counit]
  infer_instance

end CodexAIGC.ReflectorCokernelComparison
