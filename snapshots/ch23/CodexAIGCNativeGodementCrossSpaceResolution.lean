import CodexAIGCNativeGodementCrossSpace
import CodexAIGCNativeGodementAugmentationNaturality

/-! The degree-zero Godement comparison descends to the quotient and iterates
to a map of augmented resolutions over a continuous map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.NativeGodement

universe u
variable (R : Type u) [CommRing R] {S T : TopCat.{u}} (f : S ⟶ T)

private abbrev push := TopCat.Sheaf.pushforward (ModuleCat.{u} R) f

local instance : (push R f).Additive where
  map_add := by intros; rfl

private theorem augmentation_quotientProjection (X : TopCat.{u}) (A : SheafCategory R X) :
    (augmentation R X).app A ≫ (quotientProjection R X).app A = 0 :=
  NatTrans.congr_app (cokernel.condition (augmentation R X)) A

private theorem degreeZeroOverMap_toQuotient_zero
    (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (augmentation R T).app A ≫
      (degreeZeroOverMap R f A B u ≫ (push R f).map ((quotientProjection R S).app B)) = 0 := by
  rw [← Category.assoc, degreeZeroOverMap_augmentation, Category.assoc,
    ← Functor.map_comp, augmentation_quotientProjection, Functor.map_zero, comp_zero]

private def quotientOverMapDesc (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :=
  CokernelCofork.IsColimit.desc'
    (augmentationQuotientEvaluatedShortComplex_shortExact R T A).gIsCokernel
    (degreeZeroOverMap R f A B u ≫ (push R f).map ((quotientProjection R S).app B))
    (degreeZeroOverMap_toQuotient_zero R f A B u)

/-- The cokernel universal property induces the comparison of Godement quotients. -/
def quotientOverMap (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (quotientFunctor R T).obj A ⟶ (push R f).obj ((quotientFunctor R S).obj B) :=
  (quotientOverMapDesc R f A B u).val

@[reassoc]
theorem quotientProjection_overMap (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (quotientProjection R T).app A ≫ quotientOverMap R f A B u =
      degreeZeroOverMap R f A B u ≫ (push R f).map ((quotientProjection R S).app B) :=
  (quotientOverMapDesc R f A B u).property

/-- Iterating the cokernel comparison gives a map of the successive quotients. -/
def quotientIterOverMap (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (n : ℕ) → (quotientIterFunctor R T n).obj A ⟶
      (push R f).obj ((quotientIterFunctor R S n).obj B)
  | 0 => u
  | n + 1 => quotientOverMap R f _ _ (quotientIterOverMap A B u n)

/-- The degree-`n` comparison is the degree-zero comparison of the `n`th quotients. -/
def resolutionOverMapComponent (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (n : ℕ) :
    (degreeFunctor R T n).obj A ⟶ (push R f).obj ((degreeFunctor R S n).obj B) :=
  degreeZeroOverMap R f _ _ (quotientIterOverMap R f A B u n)

private theorem resolutionOverMapComponent_comm (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (n : ℕ) :
    resolutionOverMapComponent R f A B u n ≫ (push R f).map ((differential R S n).app B) =
      (differential R T n).app A ≫ resolutionOverMapComponent R f A B u (n + 1) := by
  let As := (quotientIterFunctor R T n).obj A
  let Bs := (quotientIterFunctor R S n).obj B
  let An := (quotientIterFunctor R T (n + 1)).obj A
  let Bn := (quotientIterFunctor R S (n + 1)).obj B
  let us := quotientIterOverMap R f A B u n
  let un := quotientIterOverMap R f A B u (n + 1)
  have hProjection : (quotientProjection R T).app As ≫ un =
      degreeZeroOverMap R f As Bs us ≫ (push R f).map ((quotientProjection R S).app Bs) :=
    quotientProjection_overMap R f As Bs us
  change degreeZeroOverMap R f As Bs us ≫
      (push R f).map ((quotientProjection R S).app Bs ≫ (augmentation R S).app Bn) =
    ((quotientProjection R T).app As ≫ (augmentation R T).app An) ≫
      degreeZeroOverMap R f An Bn un
  rw [Category.assoc, degreeZeroOverMap_augmentation, ← Category.assoc, hProjection,
    Category.assoc, Functor.map_comp]

/-- The canonical Godement map over `f` induced by the sheaf map `A ⟶ f_*B`. -/
def resolutionOverMap (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (resolutionFunctor R T).obj A ⟶
      ((push R f).mapHomologicalComplex (.up ℕ)).obj ((resolutionFunctor R S).obj B) where
  f := resolutionOverMapComponent R f A B u
  comm' i j hij := by
    have h : i + 1 = j := hij
    subst j
    simp only [Functor.mapHomologicalComplex_obj_d, resolutionFunctor_d]
    exact resolutionOverMapComponent_comm R f A B u i

/-- At the augmenting degree the map of resolutions lifts the original sheaf map. -/
theorem resolutionOverMap_augmentation_zero (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (resolutionAugmentation R T A).f 0 ≫ (resolutionOverMap R f A B u).f 0 =
      u ≫ (push R f).map ((resolutionAugmentation R S B).f 0) := by
  rw [resolutionAugmentation_f_zero, resolutionAugmentation_f_zero]
  exact degreeZeroOverMap_augmentation R f A B u

end CodexAIGC.MixedHodge.NativeGodement
