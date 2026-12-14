import CodexAIGCFiniteFreeTensorRepresentation
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Actual: actual finite categorical biproduct representation,
with the tensor basis coordinates as its genuine projections. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.FiniteFreeTensorRepresentation
open CategoryTheory CategoryTheory.Limits
variable {R : Type} [CommRing R] {S : Type} [AddCommGroup S] [Module R S]
  {ι : Type} [Fintype ι] (b : Module.Basis ι R S)

local instance : DecidableEq ι := Classical.decEq ι

def tensorBiproductIso (M : ModuleCat R) :
    ModuleCat.of R (S ⊗[R] M) ≅ ⨁ (fun _ : ι => M) :=
  (coordinateEquiv b M).toModuleIso ≪≫
    (ModuleCat.biproductIsoPi (fun _ : ι => M)).symm

@[reassoc]
lemma tensorBiproductIso_projection (M : ModuleCat R) (i : ι) :
    (tensorBiproductIso b M).hom ≫ biproduct.π (fun _ : ι => M) i =
      ModuleCat.ofHom ((LinearMap.proj i).comp (coordinateEquiv b M).toLinearMap) := by
  simp only [tensorBiproductIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ModuleCat.biproductIsoPi_inv_comp_π]
  rfl

@[simp]
lemma tensorBiproductIso_projection_basis_tmul
    (M : ModuleCat R) (i j : ι) (m : M) :
    ((tensorBiproductIso b M).hom ≫ biproduct.π (fun _ : ι => M) i)
      (b j ⊗ₜ[R] m) = (Pi.single (M := fun _ : ι => M) j m) i := by
  rw [tensorBiproductIso_projection]
  exact congrFun (coordinateEquiv_basis_tmul b M j m) i

@[reassoc]
lemma tensorBiproductIso_naturality {M N : ModuleCat R} (g : M ⟶ N) :
    ModuleCat.ofHom (g.hom.lTensor S) ≫ (tensorBiproductIso b N).hom =
      (tensorBiproductIso b M).hom ≫ biproduct.map (fun _ : ι => g) := by
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, biproduct.map_π, tensorBiproductIso_projection]
  rw [← Category.assoc, tensorBiproductIso_projection]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact congrFun (coordinateEquiv_naturality b g z) i

end CodexAIGC.MixedHodge.FiniteFreeTensorRepresentation





