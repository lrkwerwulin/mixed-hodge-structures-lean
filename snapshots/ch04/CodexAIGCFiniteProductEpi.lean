import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
universe u v
namespace CodexAIGC.FiniteProductEpi

theorem map_epi {C : Type u} [Category.{v} C] [Abelian C]
    {ι : Type} [Finite ι] (A B : ι → C) (f : ∀ i,A i ⟶ B i) [∀ i,Epi (f i)] :
    Epi (CategoryTheory.Limits.Pi.map f) := by
  let t : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans (fun i => f i.as)
  haveI (i : Discrete ι) : Epi (t.app i) := inferInstanceAs (Epi (f i.as))
  haveI : Epi t := NatTrans.epi_of_epi_app t
  haveI : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  haveI : HasExactLimitsOfShape (Discrete ι) C :=
    hasExactLimitsOfShape_discrete_finite C
  haveI : PreservesFiniteColimits (lim (J := Discrete ι) (C := C)) :=
    HasExactLimitsOfShape.preservesFiniteColimits
  change Epi ((lim (J := Discrete ι) (C := C)).map t)
  infer_instance

theorem isIso_lift_map {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) {ι : Type} (A : C) (B : ι → C) (φ : ∀ i,A ⟶ B i)
    [HasProduct B] [HasProduct (fun i => F.obj (B i))]
    [PreservesLimit (Discrete.functor B) F] [IsIso (Pi.lift φ)] :
    IsIso (Pi.lift (fun i => F.map (φ i))) := by
  have he : Pi.lift (fun i => F.map (φ i)) =
      F.map (Pi.lift φ) ≫ (PreservesProduct.iso F B).hom := by
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_π,Category.assoc,PreservesProduct.iso_hom,piComparison_comp_π,
      ← F.map_comp,Pi.lift_π]
  rw [he]
  infer_instance

end CodexAIGC.FiniteProductEpi
