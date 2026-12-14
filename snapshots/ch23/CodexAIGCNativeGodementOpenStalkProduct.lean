import CodexAIGCNativeGodementResolutionFlasque
import CodexAIGCNativeGodementCrossSpace

/-! Godement sections as a product of the stalks at the points of an open
set. The comparison uses the coordinates of the native resolution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.NativeGodement

universe u
variable (R : Type u) [CommRing R] {X : TopCat.{u}}

def pointSectionCast (A : SheafCategory R X) (U : Opens X) (x : X) (hx : x ∈ U) :
    pointSection R X A U x ≅ TopCat.Presheaf.stalk A.obj x :=
  eqToIso (if_pos hx)

def activeStalkCoordinates (A : SheafCategory R X) (U : Opens X) :
    (∀ x : X, pointSection R X A U x) →ₗ[R] (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj x.val)) where
  toFun s x := (pointSectionCast R A U x.val x.property).hom (s x.val)
  map_add' _ _ := by funext x; exact map_add _ _ _
  map_smul' _ _ := by funext x; exact map_smul _ _ _

def fillStalkCoordinates (A : SheafCategory R X) (U : Opens X)
    (s : ∀ x : U, ↑(TopCat.Presheaf.stalk A.obj x.val)) (x : X) :
    pointSection R X A U x :=
  if hx : x ∈ U then (pointSectionCast R A U x hx).inv (s ⟨x, hx⟩) else 0

lemma activeStalkCoordinates_fill (A : SheafCategory R X) (U : Opens X)
    (s : ∀ x : U, ↑(TopCat.Presheaf.stalk A.obj x.val)) :
    activeStalkCoordinates R A U (fillStalkCoordinates R A U s) = s := by
  funext x
  simp only [activeStalkCoordinates, LinearMap.coe_mk, AddHom.coe_mk,
    fillStalkCoordinates, dif_pos x.property]
  change ((pointSectionCast R A U x.val x.property).inv ≫
    (pointSectionCast R A U x.val x.property).hom) (s x) = s x
  rw [Iso.inv_hom_id]
  rfl

lemma fillStalkCoordinates_active (A : SheafCategory R X) (U : Opens X)
    (s : ∀ x : X, pointSection R X A U x) :
    fillStalkCoordinates R A U (activeStalkCoordinates R A U s) = s := by
  funext x
  by_cases hx : x ∈ U
  · simp only [fillStalkCoordinates, dif_pos hx]
    change ((pointSectionCast R A U x hx).hom ≫
      (pointSectionCast R A U x hx).inv) (s x) = s x
    rw [Iso.hom_inv_id]
    rfl
  · letI : Subsingleton (pointSection R X A U x) :=
      ModuleCat.subsingleton_of_isZero
        (isTerminalSkyscraperSheafObjObjOfNotMem
          (X := X) (p₀ := x) (A := TopCat.Presheaf.stalk A.obj x) hx).isZero
    exact Subsingleton.elim _ _

def activeStalkEquiv (A : SheafCategory R X) (U : Opens X) :
    (∀ x : X, pointSection R X A U x) ≃ₗ[R] (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj x.val)) :=
  LinearEquiv.ofBijective (activeStalkCoordinates R A U)
    ⟨fun s t h => by
      simpa only [fillStalkCoordinates_active] using congrArg (fillStalkCoordinates R A U) h,
      fun s => ⟨fillStalkCoordinates R A U s, activeStalkCoordinates_fill R A U s⟩⟩

/-- The product of stalks over the open, with the canonical Godement projection. -/
def sectionStalkEquiv (A : SheafCategory R X) (U : Opens X) :
    ↑(((degreeZeroFunctor R X).obj A).obj.obj (op U)) ≃ₗ[R]
      (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj x.val)) :=
  (sectionProductIso R X A U).toLinearEquiv.trans (activeStalkEquiv R A U)

theorem sectionStalkEquiv_apply (A : SheafCategory R X) (U : Opens X)
    (s : ((degreeZeroFunctor R X).obj A).obj.obj (op U)) (x : U) :
    sectionStalkEquiv R A U s x = degreeZeroCoordinate R A x.val U x.property s := by
  have h := ConcreteCategory.congr_hom (sectionProductIso_coordinate R X A U x.val) s
  exact congrArg (fun t => (pointSectionCast R A U x.val x.property).hom t) h

private theorem isIso_of_coordinateEquivs {A B : ModuleCat.{u} R} {I J : Type u}
    {P : I → ModuleCat.{u} R} {Q : J → ModuleCat.{u} R}
    (a : A ≃ₗ[R] (∀ i, ↑(P i))) (b : B ≃ₗ[R] (∀ j, ↑(Q j)))
    (e : J ≃ I) (k : ∀ j, P (e j) ≃ₗ[R] Q j) (g : A ⟶ B)
    (hg : ∀ s j, b (g s) j = k j (a s (e j))) : IsIso g := by
  let d := ((a.trans (LinearEquiv.piCongrLeft' R (fun i => ↑(P i)) e.symm)).trans
    (LinearEquiv.piCongrRight k)).trans b.symm
  have h : g = d.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply b.injective
    change b (g s) = b (d s)
    have hd : b (d s) = fun j => k j (a s (e j)) :=
      b.apply_symm_apply _
    rw [hd]
    exact funext (hg s)
  rw [h]
  infer_instance

/-- When the continuous map is bijective over the open and its stalk
maps are isomorphisms there, the Godement map on sections is an isomorphism. -/
theorem degreeZeroOverMap_app_isIso {S : TopCat.{u}} (f : S ⟶ X)
    (A : SheafCategory R X) (B : SheafCategory R S)
    (a : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) f).obj B) (U : Opens X)
    (he : Function.Bijective (fun x : ((Opens.map f).obj U) => (⟨f x.val, x.property⟩ : U)))
    (hs : ∀ x : ((Opens.map f).obj U), IsIso (stalkOverMap R f A B a x.val)) :
    IsIso ((degreeZeroOverMap R f A B a).hom.app (op U)) := by
  let e := Equiv.ofBijective _ he
  let k (x : ((Opens.map f).obj U)) :=
    letI := hs x
    (asIso (stalkOverMap R f A B a x.val)).toLinearEquiv
  refine isIso_of_coordinateEquivs R (sectionStalkEquiv R A U)
    (sectionStalkEquiv R B ((Opens.map f).obj U)) e k _ (fun s x => ?_)
  rw [sectionStalkEquiv_apply, sectionStalkEquiv_apply]
  exact ConcreteCategory.congr_hom (degreeZeroOverMap_coordinate R f A B a x.val U x.property) s

/-- The maps to the Godement sections over the members of a disjoint
family give the product comparison whenever the family covers the open. -/
theorem degreeZeroOverMap_family_app_isIso {I : Type u} {S : I → TopCat.{u}}
    (f : ∀ i, S i ⟶ X) (A : SheafCategory R X) (B : ∀ i, SheafCategory R (S i))
    (a : ∀ i, A ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (f i)).obj (B i)) (U : Opens X)
    (he : Function.Bijective (fun x : Σ i, ((Opens.map (f i)).obj U) =>
      (⟨f x.1 x.2.val, x.2.property⟩ : U)))
    (hs : ∀ (i : I) (x : ((Opens.map (f i)).obj U)),
      IsIso (stalkOverMap R (f i) A (B i) (a i) x.val)) :
    IsIso (ModuleCat.ofHom (LinearMap.pi (fun i =>
      ((degreeZeroOverMap R (f i) A (B i) (a i)).hom.app (op U)).hom))) := by
  let e := Equiv.ofBijective _ he
  let k (x : Σ i, ((Opens.map (f i)).obj U)) :=
    letI := hs x.1 x.2
    (asIso (stalkOverMap R (f x.1) A (B x.1) (a x.1) x.2.val)).toLinearEquiv
  let dest := (LinearEquiv.piCongrRight (fun i =>
    sectionStalkEquiv R (B i) ((Opens.map (f i)).obj U))).trans
      (LinearEquiv.piCurry R (fun i (x : ((Opens.map (f i)).obj U)) =>
        ↑(TopCat.Presheaf.stalk (B i).obj x.val))).symm
  refine isIso_of_coordinateEquivs R (sectionStalkEquiv R A U) dest e k _ (fun s x => ?_)
  change sectionStalkEquiv R (B x.1) ((Opens.map (f x.1)).obj U)
      (((degreeZeroOverMap R (f x.1) A (B x.1) (a x.1)).hom.app (op U)) s) x.2 =
    k x (sectionStalkEquiv R A U s (e x))
  rw [sectionStalkEquiv_apply, sectionStalkEquiv_apply]
  exact ConcreteCategory.congr_hom
    (degreeZeroOverMap_coordinate R (f x.1) A (B x.1) (a x.1) x.2.val U x.2.property) s

end CodexAIGC.MixedHodge.NativeGodement
