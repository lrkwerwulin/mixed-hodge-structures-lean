import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Reflective

/-! Colimit preservation descends through a reflective left adjoint.
This is a categorical transport lemma, independent of sheaf acyclicity. -/
noncomputable section
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge
universe u v w j
variable {A : Type u} {B : Type v} {D : Type w}
  [Category A] [Category B] [Category D]
  {J : Type j} [Category J]

theorem preservesColimit_of_reflective_composite
    (L : A ⥤ B) (R : B ⥤ A) (adj : L ⊣ R) [R.Full] [R.Faithful]
    (G : B ⥤ D) (F : J ⥤ B) [HasColimit (F ⋙ R)]
    [PreservesColimit (F ⋙ R) (L ⋙ G)] : PreservesColimit F G := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  let c := colimit.cocone (F ⋙ R)
  have hc := colimit.isColimit (F ⋙ R)
  have hL : IsColimit (L.mapCocone c) := isColimitOfPreserves L hc
  have hLG : IsColimit (G.mapCocone (L.mapCocone c)) :=
    isColimitOfPreserves (L ⋙ G) hc
  letI : PreservesColimit ((F ⋙ R) ⋙ L) G :=
    preservesColimit_of_preserves_colimit_cocone hL hLG
  let e : (F ⋙ R) ⋙ L ≅ F :=
    Functor.associator F R L ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit) ≪≫
      Functor.rightUnitor F
  exact preservesColimit_of_iso_diagram G e

end CodexAIGC.MixedHodge
