import CodexAIGCBifilteredTensorMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K]
variable {C D C' D' : CochainComplex (ModuleCat.{u} K) ℤ}

def complexIso (e : C ≅ C') (f : D ≅ D') : complex C D ≅ complex C' D' :=
  let T := (MonoidalCategory.curriedTensor (ModuleCat.{u} K)).map₂CochainComplex
  (Iso.app (T.mapIso e) D) ≪≫ ((T.obj C').mapIso f)
theorem complexIso_hom (e : C ≅ C') (f : D ≅ D') :
    (complexIso e f).hom = HomologicalComplex.tensorHom e.hom f.hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (HomologicalComplex.tensorHom e.hom (𝟙 D)).f n ≫
    (HomologicalComplex.tensorHom (𝟙 C') f.hom).f n =
    (HomologicalComplex.tensorHom e.hom f.hom).f n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change ((HomologicalComplex.tensorHom (𝟙 C') f.hom).f n).hom
    (((HomologicalComplex.tensorHom e.hom (𝟙 D)).f n).hom
      ((ιTensorObj C D i j n hij).hom t)) =
    ((HomologicalComplex.tensorHom e.hom f.hom).f n).hom
      ((ιTensorObj C D i j n hij).hom t)
  rw [tensorHom_inclusion,tensorHom_inclusion,tensorHom_inclusion]
  simp only [HomologicalComplex.id_f,ModuleCat.hom_id,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
theorem complexIso_inv (e : C ≅ C') (f : D ≅ D') :
    (complexIso e f).inv = HomologicalComplex.tensorHom e.inv f.inv := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (HomologicalComplex.tensorHom (𝟙 C') f.inv).f n ≫
    (HomologicalComplex.tensorHom e.inv (𝟙 D)).f n =
    (HomologicalComplex.tensorHom e.inv f.inv).f n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change ((HomologicalComplex.tensorHom e.inv (𝟙 D)).f n).hom
    (((HomologicalComplex.tensorHom (𝟙 C') f.inv).f n).hom
      ((ιTensorObj C' D' i j n hij).hom t)) =
    ((HomologicalComplex.tensorHom e.inv f.inv).f n).hom
      ((ιTensorObj C' D' i j n hij).hom t)
  rw [tensorHom_inclusion,tensorHom_inclusion,tensorHom_inclusion]
  simp only [HomologicalComplex.id_f,ModuleCat.hom_id,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
end CodexAIGC.MixedHodge.CochainTensor