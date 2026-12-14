import CodexAIGCNativeGodementDegreeZero
import CodexAIGCSheafPullbackStalk
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-! The degree-zero Godement map over a continuous map of spaces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Presheaf (germ stalk stalkPushforward)
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.NativeGodement

universe u
variable (R : Type u) [CommRing R] {S T : TopCat.{u}} (f : S ⟶ T)

private abbrev pull := TopCat.Sheaf.pullback (ModuleCat.{u} R) f
private abbrev push := TopCat.Sheaf.pushforward (ModuleCat.{u} R) f
private abbrev pullPush := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f
private abbrev stalkAt (X : TopCat.{u}) (x : X) :=
  TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x

/-- The sheaf pullback stalk comparison is natural in the sheaf. -/
@[reassoc]
theorem pullbackStalk_naturality {A B : SheafCategory R T} (h : A ⟶ B) (x : S) :
    (stalkAt R S x).map ((pull R f).map h) ≫
      (CodexAIGC.SheafPullbackStalk.iso R f B x).hom =
    (CodexAIGC.SheafPullbackStalk.iso R f A x).hom ≫ (stalkAt R T (f x)).map h := by
  let eA := CodexAIGC.SheafPullbackStalk.iso R f A x
  let eB := CodexAIGC.SheafPullbackStalk.iso R f B x
  let a := pullPush R f
  apply (cancel_epi eA.inv).mp
  apply TopCat.Presheaf.stalk_hom_ext A.obj
  intro V hx
  let U := Opens.comap f.hom V
  let g := TopCat.Presheaf.germ A.obj V (f x) hx
  have hA : g ≫ eA.inv = (a.unit.app A).hom.app (op V) ≫
      TopCat.Presheaf.germ ((pull R f).obj A).obj U x hx := by
    apply (cancel_mono eA.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      (CodexAIGC.SheafPullbackStalk.germ_normalized R f A x V hx).symm
  have hη : h.hom.app (op V) ≫ (a.unit.app B).hom.app (op V) =
      (a.unit.app A).hom.app (op V) ≫ ((pull R f).map h).hom.app (op U) :=
    congrArg (fun m : A ⟶ (push R f).obj ((pull R f).obj B) => m.hom.app (op V))
      (a.unit.naturality h)
  change g ≫ eA.inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map ((pull R f).map h).hom ≫ eB.hom =
    g ≫ eA.inv ≫ eA.hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (f x)).map h.hom
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc g eA.inv, hA]
  simp only [g, Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  rw [← Category.assoc ((a.unit.app A).hom.app (op V)), ← hη, Category.assoc]
  dsimp only [a, U, eB]
  rw [CodexAIGC.SheafPullbackStalk.germ_normalized R f B x V hx]

/-- The component over a point uses the stalk of the transposed sheaf map. -/
def degreeZeroPointComparison (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (x : S) :
    (pull R f).obj ((degreeZeroFunctor R T).obj A) ⟶ (pointFunctor R S x).obj B := by
  let DX := (degreeZeroFunctor R T).obj A
  let sx := stalkAt R S x
  let sy := stalkAt R T (f x)
  let aY := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) (f x)
  let aX := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x
  let mate := ((pullPush R f).homEquiv A B).symm u
  exact (aX.homEquiv _ _)
    ((CodexAIGC.SheafPullbackStalk.iso R f DX x).hom ≫
      sy.map ((projection R T (f x)).app A) ≫ aY.counit.app (sy.obj A) ≫
      (CodexAIGC.SheafPullbackStalk.iso R f A x).inv ≫ sx.map mate)

/-- The product of the pointwise maps gives a degree-zero Godement map
lying over the indicated continuous map. -/
def degreeZeroOverMap (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (degreeZeroFunctor R T).obj A ⟶ (push R f).obj ((degreeZeroFunctor R S).obj B) :=
  ((pullPush R f).homEquiv _ _)
    (Pi.lift (degreeZeroPointComparison R f A B u) ≫ (piObjIso (pointFunctor R S) B).inv)

private theorem degreeZeroOverMap_projection (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (x : S) :
    degreeZeroOverMap R f A B u ≫ (push R f).map ((projection R S x).app B) =
      ((pullPush R f).homEquiv _ _) (degreeZeroPointComparison R f A B u x) := by
  unfold degreeZeroOverMap
  rw [← Adjunction.homEquiv_naturality_right]
  simp only [projection, Category.assoc, piObjIso_inv_comp_π, Pi.lift_π]

/-- The stalk map associated to a sheaf map into a direct image. -/
def stalkOverMap (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (x : S) : (stalkAt R T (f x)).obj A ⟶
      (stalkAt R S x).obj B :=
  (stalkAt R T (f x)).map u ≫ stalkPushforward (ModuleCat.{u} R) f B.obj x

@[reassoc]
theorem germ_stalkOverMap (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (x : S) (V : Opens T) (hx : f x ∈ V) :
    germ A.obj V (f x) hx ≫ stalkOverMap R f A B u x =
      u.hom.app (op V) ≫ germ B.obj ((Opens.map f).obj V) x hx := by
  change germ A.obj V (f x) hx ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (f x)).map u.hom ≫
        stalkPushforward (ModuleCat.{u} R) f B.obj x = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  exact congrArg (fun m => u.hom.app (op V) ≫ m)
    (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{u} R) f B.obj V x hx)

private theorem germ_pullbackStalk_inv (A : SheafCategory R T) (x : S) (V : Opens T)
    (hx : f x ∈ V) :
    germ A.obj V (f x) hx ≫ (CodexAIGC.SheafPullbackStalk.iso R f A x).inv =
      ((pullPush R f).unit.app A).hom.app (op V) ≫
        germ ((pull R f).obj A).obj ((Opens.map f).obj V) x hx := by
  apply (cancel_mono (CodexAIGC.SheafPullbackStalk.iso R f A x).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (CodexAIGC.SheafPullbackStalk.germ_normalized R f A x V hx).symm

/-- The stalk map over a continuous map is the stalk of the adjoint map
under the pullback stalk comparison. -/
theorem pullbackStalk_inv_map (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (x : S) :
    (CodexAIGC.SheafPullbackStalk.iso R f A x).inv ≫
      (stalkAt R S x).map (((pullPush R f).homEquiv A B).symm u) =
    stalkOverMap R f A B u x := by
  let a := pullPush R f
  let v := (a.homEquiv A B).symm u
  have hv : a.unit.app A ≫ (push R f).map v = u := (a.homEquiv A B).apply_symm_apply u
  apply TopCat.Presheaf.stalk_hom_ext A.obj
  intro V hx
  have hV : (a.unit.app A).hom.app (op V) ≫ v.hom.app (op ((Opens.map f).obj V)) =
      u.hom.app (op V) :=
    congrArg (fun m : A ⟶ (push R f).obj B => m.hom.app (op V)) hv
  change germ A.obj V (f x) hx ≫ (CodexAIGC.SheafPullbackStalk.iso R f A x).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map v.hom =
    germ A.obj V (f x) hx ≫ stalkOverMap R f A B u x
  rw [← Category.assoc, germ_pullbackStalk_inv, Category.assoc,
    TopCat.Presheaf.stalkFunctor_map_germ, ← Category.assoc, hV, germ_stalkOverMap]

private abbrev skyscraperSectionToStalk {X : TopCat.{u}} (x : X) (M : ModuleCat.{u} R)
    (U : Opens X) (hx : x ∈ U) :
    ((skyscraperSheafFunctor x).obj M).obj.obj (op U) ⟶ M :=
  eqToHom (if_pos hx)

private theorem stalkSkyscraper_homEquiv_app {X : TopCat.{u}} (x : X)
    (F : SheafCategory R X) (M : ModuleCat.{u} R) (v : (stalkAt R X x).obj F ⟶ M)
    (U : Opens X) (hx : x ∈ U) :
    (((stalkSkyscraperSheafAdjunction x).homEquiv F M) v).hom.app (op U) ≫
      skyscraperSectionToStalk R x M U hx = germ F.obj U x hx ≫ v := by
  rw [Adjunction.homEquiv_unit]
  change ((StalkSkyscraperPresheafAdjunctionAuxs.unit x).app F.obj).app (op U) ≫
      (SkyscraperPresheafFunctor.map' x v).app (op U) ≫ eqToHom (if_pos hx) = _
  simp only [StalkSkyscraperPresheafAdjunctionAuxs.unit_app,
    StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app,
    SkyscraperPresheafFunctor.map'_app, Opposite.unop_op, dif_pos hx,
    Category.assoc, Category.id_comp, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rfl

/-- The canonical stalk coordinate of a degree-zero Godement section. -/
def degreeZeroCoordinate {X : TopCat.{u}} (F : SheafCategory R X) (x : X)
    (U : Opens X) (hx : x ∈ U) :
    ((degreeZeroFunctor R X).obj F).obj.obj (op U) ⟶ stalk F.obj x :=
  ((projection R X x).app F).hom.app (op U) ≫
    skyscraperSectionToStalk R x (stalk F.obj x) U hx

/-- The degree-zero map sends the stalk coordinate at `f x` through
the stalk map over `f` to the coordinate at `x`. -/
theorem degreeZeroOverMap_coordinate (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) (x : S) (V : Opens T) (hx : f x ∈ V) :
    (degreeZeroOverMap R f A B u).hom.app (op V) ≫
      degreeZeroCoordinate R B x ((Opens.map f).obj V) hx =
    degreeZeroCoordinate R A (f x) V hx ≫ stalkOverMap R f A B u x := by
  let DX := (degreeZeroFunctor R T).obj A
  let U := (Opens.map f).obj V
  let sy := stalkAt R T (f x)
  let aY := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) (f x)
  let aX := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x
  let w := sy.map ((projection R T (f x)).app A) ≫ aY.counit.app (sy.obj A)
  let eA := CodexAIGC.SheafPullbackStalk.iso R f A x
  let eD := CodexAIGC.SheafPullbackStalk.iso R f DX x
  let xmap := (stalkAt R S x).map (((pullPush R f).homEquiv A B).symm u)
  let v := eD.hom ≫ w ≫ eA.inv ≫ xmap
  have hπ := congrArg
    (fun m : DX ⟶ (push R f).obj ((pointFunctor R S x).obj B) => m.hom.app (op V))
    (degreeZeroOverMap_projection R f A B u x)
  change (degreeZeroOverMap R f A B u).hom.app (op V) ≫
      ((projection R S x).app B).hom.app (op U) =
    ((pullPush R f).unit.app DX).hom.app (op V) ≫
      (((aX.homEquiv ((pull R f).obj DX) (stalk B.obj x)) v).hom.app (op U)) at hπ
  have hFrom : (aY.homEquiv DX (sy.obj A)) w = (projection R T (f x)).app A :=
    (aY.homEquiv DX (sy.obj A)).apply_symm_apply _
  have hSource : degreeZeroCoordinate R A (f x) V hx = germ DX.obj V (f x) hx ≫ w := by
    unfold degreeZeroCoordinate
    rw [← hFrom]
    exact stalkSkyscraper_homEquiv_app R (f x) DX _ w V hx
  have hGerm : ((pullPush R f).unit.app DX).hom.app (op V) ≫
      germ ((pull R f).obj DX).obj U x hx ≫ eD.hom = germ DX.obj V (f x) hx :=
    CodexAIGC.SheafPullbackStalk.germ_normalized R f DX x V hx
  have hInv : eA.inv ≫ xmap = stalkOverMap R f A B u x := pullbackStalk_inv_map R f A B u x
  calc
    _ = (((pullPush R f).unit.app DX).hom.app (op V) ≫
        germ ((pull R f).obj DX).obj U x hx ≫ eD.hom) ≫ w ≫ (eA.inv ≫ xmap) := by
      unfold degreeZeroCoordinate
      rw [← Category.assoc, hπ, Category.assoc, stalkSkyscraper_homEquiv_app]
      simp only [v, Category.assoc]
    _ = _ := by
      rw [hGerm, hInv, hSource]
      simp only [w, Category.assoc]

private theorem degreeZeroPointComparison_augmentation
    (A : SheafCategory R T) (B : SheafCategory R S) (u : A ⟶ (push R f).obj B) (x : S) :
    (pull R f).map ((augmentation R T).app A) ≫ degreeZeroPointComparison R f A B u x =
      ((pullPush R f).homEquiv A B).symm u ≫ (pointUnit R S x).app B := by
  let aX := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x
  let aY := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) (f x)
  let sx := stalkAt R S x
  let sy := stalkAt R T (f x)
  let mate := ((pullPush R f).homEquiv A B).symm u
  let DX := (degreeZeroFunctor R T).obj A
  let v := (CodexAIGC.SheafPullbackStalk.iso R f DX x).hom ≫
      sy.map ((projection R T (f x)).app A) ≫ aY.counit.app (sy.obj A) ≫
      (CodexAIGC.SheafPullbackStalk.iso R f A x).inv ≫ sx.map mate
  have hv : sx.map ((pull R f).map ((augmentation R T).app A)) ≫ v = sx.map mate := by
    have hStalk : sx.map ((pull R f).map ((augmentation R T).app A)) ≫
        (CodexAIGC.SheafPullbackStalk.iso R f DX x).hom =
        (CodexAIGC.SheafPullbackStalk.iso R f A x).hom ≫
          sy.map ((augmentation R T).app A) :=
      pullbackStalk_naturality R f ((augmentation R T).app A) x
    have hProjection : sy.map ((augmentation R T).app A) ≫
        sy.map ((projection R T (f x)).app A) = sy.map ((pointUnit R T (f x)).app A) := by
      rw [← sy.map_comp, augmentation_projection_app]
    have hTriangle : sy.map ((pointUnit R T (f x)).app A) ≫ aY.counit.app (sy.obj A) =
        𝟙 _ := aY.left_triangle_components A
    dsimp only [v]
    rw [reassoc_of% hStalk, reassoc_of% hProjection, reassoc_of% hTriangle]
    simp only [Iso.hom_inv_id_assoc]
  have hUnit : (aX.homEquiv B (sx.obj B)) (𝟙 _) = (pointUnit R S x).app B :=
    aX.homEquiv_id B
  change (pull R f).map ((augmentation R T).app A) ≫ (aX.homEquiv _ (sx.obj B)) v =
    mate ≫ (pointUnit R S x).app B
  rw [← hUnit, ← aX.homEquiv_naturality_left, ← aX.homEquiv_naturality_left, hv,
    Category.comp_id]
  rfl

/-- The degree-zero comparison respects the actual Godement augmentation. -/
theorem degreeZeroOverMap_augmentation (A : SheafCategory R T) (B : SheafCategory R S)
    (u : A ⟶ (push R f).obj B) :
    (augmentation R T).app A ≫ degreeZeroOverMap R f A B u =
      u ≫ (push R f).map ((augmentation R S).app B) := by
  let a := pullPush R f
  let D := (degreeZeroFunctor R S).obj B
  let mate := (a.homEquiv A B).symm u
  let g := Pi.lift (degreeZeroPointComparison R f A B u) ≫ (piObjIso (pointFunctor R S) B).inv
  have hmate : (a.homEquiv A B) mate = u := (a.homEquiv A B).apply_symm_apply u
  change (augmentation R T).app A ≫ (a.homEquiv _ D) g =
    u ≫ (push R f).map ((augmentation R S).app B)
  rw [← hmate, ← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
  apply congrArg (a.homEquiv A D)
  apply (cancel_mono (piObjIso (pointFunctor R S) B).hom).mp
  apply Pi.hom_ext
  intro x
  simp only [g, Category.assoc, piObjIso_hom_comp_π, piObjIso_inv_comp_π, Pi.lift_π]
  change (pull R f).map ((augmentation R T).app A) ≫ degreeZeroPointComparison R f A B u x =
    mate ≫ (augmentation R S).app B ≫ (projection R S x).app B
  rw [augmentation_projection_app]
  exact degreeZeroPointComparison_augmentation R f A B u x

end CodexAIGC.MixedHodge.NativeGodement
