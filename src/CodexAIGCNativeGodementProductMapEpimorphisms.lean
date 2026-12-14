import Mathlib.CategoryTheory.Limits.Shapes.Products
import CodexAIGCNativeModuleSheafResolutions
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Actual: module products preserve epimorphisms. A product-preserving
functor into modules maps a product morphism to an epimorphism whenever
each actual image component is epic. This makes no AB4-star assertion
about the domain category of sheaves. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u v
variable (R : Type u) [Ring R]

theorem modulePiMap_epi {ι : Type u} {A B : ι → ModuleCat.{u} R}
    (f : ∀ i, A i ⟶ B i) [∀ i, Epi (f i)] : Epi (Limits.Pi.map f) := by
  let η : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans (fun i => f i.as)
  haveI : Epi η := (NatTrans.epi_iff_epi_app η).mpr (fun i => inferInstanceAs (Epi (f i.as)))
  exact inferInstanceAs (Epi ((lim (J := Discrete ι) (C := ModuleCat.{u} R)).map η))

theorem mapPiMap_epi_of_components {C : Type v} [Category C] {ι : Type u}
    (H : C ⥤ ModuleCat.{u} R) [PreservesLimitsOfShape (Discrete ι) H]
    {A B : ι → C} [HasProduct A] [HasProduct B]
    (f : ∀ i, A i ⟶ B i) [∀ i, Epi (H.map (f i))] :
    Epi (H.map (Limits.Pi.map f)) := by
  have h : H.map (Limits.Pi.map f) ≫ piComparison H B =
      piComparison H A ≫ Limits.Pi.map (fun i => H.map (f i)) := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π]
    rw [← CategoryTheory.Functor.map_comp, Limits.Pi.map_π, CategoryTheory.Functor.map_comp,
      ← Category.assoc, piComparison_comp_π]
  haveI : Epi (Limits.Pi.map (fun i => H.map (f i))) := modulePiMap_epi R _
  haveI : Epi (H.map (Limits.Pi.map f) ≫ piComparison H B) := by
    rw [h]
    infer_instance
  exact (epi_comp_iff_of_isIso (H.map (Limits.Pi.map f)) (piComparison H B)).mp inferInstance

end CodexAIGC.MixedHodge.NativeGodement

