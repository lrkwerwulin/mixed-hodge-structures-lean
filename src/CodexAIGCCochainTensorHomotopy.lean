import CodexAIGCFilteredCochainHomotopy
import CodexAIGCCochainTensorCoordinates
import Mathlib.Algebra.Homology.BifunctorHomotopy
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory Limits MonoidalCategory
variable {K : Type u} [Field K]
  {C C' D D' : CochainComplex (ModuleCat.{u} K) ℤ}

def tensorHomotopyLeft {f g : C ⟶ C'} (h : Homotopy f g) (k : D ⟶ D') :
    Homotopy (HomologicalComplex.tensorHom f k) (HomologicalComplex.tensorHom g k) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h k (curriedTensor (ModuleCat.{u} K))
    (ComplexShape.up ℤ)

def tensorHomotopyRight (f : C ⟶ C') {g k : D ⟶ D'} (h : Homotopy g k) :
    Homotopy (HomologicalComplex.tensorHom f g) (HomologicalComplex.tensorHom f k) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ f h (curriedTensor (ModuleCat.{u} K))
    (ComplexShape.up ℤ)

theorem tensorHom_comp {C'' D'' : CochainComplex (ModuleCat.{u} K) ℤ}
    (f : C ⟶ C') (g : D ⟶ D') (f' : C' ⟶ C'') (g' : D' ⟶ D'') :
    HomologicalComplex.tensorHom f g ≫ HomologicalComplex.tensorHom f' g'=
      HomologicalComplex.tensorHom (f ≫ f') (g ≫ g') := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp [HomologicalComplex.tensorHom,HomologicalComplex.mapBifunctorMap]
  rw [whisker_exchange_assoc (f'.f i) (g.f j)]

theorem tensorHom_id : HomologicalComplex.tensorHom (𝟙 C) (𝟙 D)=
    𝟙 (HomologicalComplex.tensorObj C D) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp [HomologicalComplex.tensorHom,HomologicalComplex.mapBifunctorMap]

def tensorHomotopyEquiv (h : HomotopyEquiv C C') (k : HomotopyEquiv D D') :
    HomotopyEquiv (HomologicalComplex.tensorObj C D) (HomologicalComplex.tensorObj C' D') where
  hom := HomologicalComplex.tensorHom h.hom k.hom
  inv := HomologicalComplex.tensorHom h.inv k.inv
  homotopyHomInvId := by
    have hh := (tensorHomotopyLeft h.homotopyHomInvId (k.hom ≫ k.inv)).trans
      (tensorHomotopyRight (𝟙 C) k.homotopyHomInvId)
    rw [tensorHom_comp]
    simpa only [tensorHom_id] using hh
  homotopyInvHomId := by
    have hh := (tensorHomotopyLeft h.homotopyInvHomId (k.inv ≫ k.hom)).trans
      (tensorHomotopyRight (𝟙 C') k.homotopyInvHomId)
    rw [tensorHom_comp]
    simpa only [tensorHom_id] using hh

end CodexAIGC.MixedHodge.CochainTensor


