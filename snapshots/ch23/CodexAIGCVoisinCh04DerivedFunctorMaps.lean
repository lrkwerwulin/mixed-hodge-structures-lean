import CodexAIGCVoisinCh04HomologicalDefinitions

/-! The actual right-derived functor and its canonical computation
with any chosen injective resolutions. This file does not assert
the still separate long exact sequence or acyclic-resolution theorem. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.Voisin.Ch04
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type*} [Category* D] [Abelian D]

abbrev RightDerived (F : C ⥤ D) [F.Additive] (n : ℕ) := F.rightDerived n

def derivedZeroIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] :
    RightDerived F 0 ≅ F := F.rightDerivedZeroIsoSelf

theorem injective_derivedAcyclic (F : C ⥤ D) [F.Additive] (A : C) [Injective A] :
    DerivedAcyclic F A := fun n => F.isZero_rightDerived_obj_injective_succ n A

def derivedComputedUsing (F : C ⥤ D) [F.Additive] {A : C}
    (I : InjectiveResolution A) (n : ℕ) :
    (RightDerived F n).obj A ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology n :=
  I.isoRightDerivedObj F n

theorem proposition_4_30 (F : C ⥤ D) [F.Additive] {A B : C} (f : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) (n : ℕ) :
    (RightDerived F n).map f = (derivedComputedUsing F I n).hom ≫
      (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map
        (InjectiveResolution.desc f J I) ≫ (derivedComputedUsing F J n).inv :=
  F.rightDerived_map_eq n f (InjectiveResolution.desc f J I)
    (InjectiveResolution.desc_commutes f J I)

theorem derived_map_independent_of_lift (F : C ⥤ D) [F.Additive] {A B : C}
    (f : A ⟶ B) (I : InjectiveResolution A) (J : InjectiveResolution B) (n : ℕ)
    (g h : I.cocomplex ⟶ J.cocomplex)
    (hg : I.ι ≫ g = (CochainComplex.single₀ C).map f ≫ J.ι)
    (hh : I.ι ≫ h = (CochainComplex.single₀ C).map f ≫ J.ι) :
    (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map g =
      (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map h := by
  have he := (F.rightDerived_map_eq n f g hg).symm.trans (F.rightDerived_map_eq n f h hh)
  simp only [← Category.assoc] at he
  exact (cancel_epi (I.isoRightDerivedObj F n).hom).mp
    ((cancel_mono (J.isoRightDerivedObj F n).inv).mp he)

end CodexAIGC.Voisin.Ch04
