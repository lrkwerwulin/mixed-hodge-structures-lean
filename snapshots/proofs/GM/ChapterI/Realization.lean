/-
Copyright (c) 2026. Released under Apache 2.0 license.

Gelfand--Manin I.3.2: the quotient-topology realization of a simplicial
TOPOLOGICAL space. This is not defined to be the diagonal realization.
-/
module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

set_option autoImplicit false

universe u v

open CategoryTheory Opposite

namespace GM.ChapterI

noncomputable section

abbrev SimplicialSpace := SimplicialObject TopCat.{u}

namespace Realization

/-- We use mathlib's actual cosimplicial topological simplex (with its ULift). -/
abbrev simplex (n : SimplexCategory) : TopCat.{u} :=
  SimplexCategory.toTop.obj n

/-- The disjoint union in I.3.2(b), with the coproduct of product topologies. -/
abbrev Cell (X : SimplicialSpace.{u}) : Type u :=
  Σ n : SimplexCategory, simplex.{u} n × X.obj (op n)

/-- The generating identifications in the geometric realization. -/
inductive Rel (X : SimplicialSpace.{u}) : Cell X → Cell X → Prop
  | of_map {n m : SimplexCategory} (f : n ⟶ m)
      (t : simplex.{u} n) (x : X.obj (op m)) :
      Rel X ⟨n, t, X.map f.op x⟩
        ⟨m, SimplexCategory.toTop.map f t, x⟩

end Realization

/-- I.3.2(b), with the quotient topology supplied by mathlib. -/
abbrev Realization (X : SimplicialSpace.{u}) : Type u :=
  Quot (Realization.Rel X)

namespace Realization

/-- The class of `(t,x)` in degree n. -/
def mk (X : SimplicialSpace.{u}) (n : SimplexCategory)
    (t : simplex.{u} n) (x : X.obj (op n)) : Realization X :=
  Quot.mk (Rel X) ⟨n, t, x⟩

/-- The quotient relation, including both face and degeneracy identifications. -/
theorem mk_map (X : SimplicialSpace.{u}) {n m : SimplexCategory}
    (f : n ⟶ m) (t : simplex.{u} n) (x : X.obj (op m)) :
    mk X n t (X.map f.op x) =
      mk X m (SimplexCategory.toTop.map f t) x :=
  Quot.sound (Rel.of_map f t x)

/-- Each cell inclusion is continuous in BOTH coordinates. -/
def cellMap (X : SimplicialSpace.{u}) (n : SimplexCategory) :
    C(simplex.{u} n × X.obj (op n), Realization X) where
  toFun p := mk X n p.1 p.2
  continuous_toFun := by
    exact continuous_quot_mk.comp
      (@continuous_sigmaMk SimplexCategory
        (fun m => simplex.{u} m × X.obj (op m)) _ n)

/-- Compatibility with all simplicial identifications. -/
def Compatible (X : SimplicialSpace.{u}) {Y : Type v} [TopologicalSpace Y]
    (g : ∀ n, C(simplex.{u} n × X.obj (op n), Y)) : Prop :=
  ∀ {n m : SimplexCategory} (f : n ⟶ m)
    (t : simplex.{u} n) (x : X.obj (op m)),
    g n (t, X.map f.op x) = g m (SimplexCategory.toTop.map f t, x)

/-- The concrete universal property of the quotient realization. -/
def lift (X : SimplicialSpace.{u}) {Y : Type v} [TopologicalSpace Y]
    (g : ∀ n, C(simplex.{u} n × X.obj (op n), Y))
    (hg : Compatible X g) : C(Realization X, Y) where
  toFun := Quot.lift (fun z : Cell X => g z.1 z.2) (by
    intro a b h
    cases h with
    | of_map f t x => exact hg f t x)
  continuous_toFun := continuous_quot_lift _
    (continuous_sigma (fun n => (g n).continuous))

@[simp]
theorem lift_mk (X : SimplicialSpace.{u}) {Y : Type v} [TopologicalSpace Y]
    (g : ∀ n, C(simplex.{u} n × X.obj (op n), Y))
    (hg : Compatible X g) (n : SimplexCategory)
    (t : simplex.{u} n) (x : X.obj (op n)) :
    lift X g hg (mk X n t x) = g n (t, x) := rfl

/-- A continuous map out of the realization is determined on its cells. -/
theorem hom_ext {X : SimplicialSpace.{u}} {Y : Type v} [TopologicalSpace Y]
    {f g : C(Realization X, Y)}
    (h : ∀ n t x, f (mk X n t x) = g (mk X n t x)) : f = g := by
  apply ContinuousMap.ext
  intro q
  exact Quot.inductionOn q (fun z => h z.1 z.2.1 z.2.2)

/-- Realize a morphism of simplicial topological spaces. -/
def map {X Y : SimplicialSpace.{u}} (η : X ⟶ Y) :
    C(Realization X, Realization Y) :=
  lift X (fun n =>
    { toFun p := mk Y n p.1 (η.app (op n) p.2)
      continuous_toFun := continuous_quot_mk.comp
        (continuous_sigmaMk.comp
          (continuous_fst.prodMk ((η.app (op n)).hom.continuous.comp continuous_snd))) })
    (by
      intro n m f t x
      have h := ConcreteCategory.congr_hom (η.naturality f.op) x
      change η.app (op n) (X.map f.op x) =
        Y.map f.op (η.app (op m) x) at h
      change mk Y n t (η.app (op n) (X.map f.op x)) =
        mk Y m (SimplexCategory.toTop.map f t) (η.app (op m) x)
      rw [h]
      exact mk_map Y f t (η.app (op m) x))

@[simp]
theorem map_mk {X Y : SimplicialSpace.{u}} (η : X ⟶ Y)
    (n : SimplexCategory) (t : simplex.{u} n) (x : X.obj (op n)) :
    map η (mk X n t x) = mk Y n t (η.app (op n) x) := rfl

@[simp]
theorem map_id (X : SimplicialSpace.{u}) :
    map (𝟙 X) = ContinuousMap.id (Realization X) := by
  apply hom_ext
  intro n t x
  rfl

@[simp]
theorem map_comp {X Y Z : SimplicialSpace.{u}} (η : X ⟶ Y) (θ : Y ⟶ Z) :
    map (η ≫ θ) = (map θ).comp (map η) := by
  apply hom_ext
  intro n t x
  rfl

/-- The quotient construction is a functor, not just an object assignment. -/
def functor : SimplicialSpace.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Realization X)
  map η := TopCat.ofHom (map η)
  map_id X := by
    apply TopCat.hom_ext
    exact map_id X
  map_comp η θ := by
    apply TopCat.hom_ext
    exact map_comp η θ

end Realization

end

end GM.ChapterI
