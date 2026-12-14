import CodexAIGCStacksEtaleNeighborhood431
import CodexAIGCStacksTopologicalKrullDimensionAt0055
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Actual fibres over an elementary étale neighbourhood

The comparison is the native cartesian map of scheme-theoretic fibres. Elementarity
makes the actual residue-field map an isomorphism. A final equality transport uses
`U.map_point` to land in the literal original fibre at `s`.

The local dimension statements concern corresponding points of these actual fibres;
no global ambient dimension bound or finite-neighbourhood existence is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace CodexAIGC.Stacks.ElementaryEtaleFiber431

variable {X S : Scheme.{u}} {s : S}

/-- The native comparison to the fibre at the actual image of `U.point`. -/
def fiberMap (f : X ⟶ S) (U : EtaleNeighborhood S s) :
    (pullback.snd f U.toBase).fiber U.point ⟶ f.fiber (U.toBase U.point) :=
  pullback.map _ _ _ _ (pullback.fst f U.toBase)
    (Spec.map (U.toBase.residueFieldMap U.point)) U.toBase
    (pullback.condition f U.toBase).symm (by simp)

/-- The comparison is cartesian over the actual map of residue fields. -/
theorem fiberMap_isPullback (f : X ⟶ S) (U : EtaleNeighborhood S s) :
    IsPullback (fiberMap f U)
      ((pullback.snd f U.toBase).fiberToSpecResidueField U.point)
      (f.fiberToSpecResidueField (U.toBase U.point))
      (Spec.map (U.toBase.residueFieldMap U.point)) := by
  simpa only [fiberMap] using
    (isPullback_fiberToSpecResidueField_of_isPullback
      (IsPullback.of_hasPullback f U.toBase) U.point)

/-- The actual fibre comparison preserves projection to the original scheme `X`. -/
theorem fiberMap_fiberι (f : X ⟶ S) (U : EtaleNeighborhood S s) :
    fiberMap f U ≫ f.fiberι (U.toBase U.point) =
      (pullback.snd f U.toBase).fiberι U.point ≫ pullback.fst f U.toBase := by
  simp [fiberMap, Scheme.Hom.fiberι]

/-- Compatibility with the actual canonical residue-field projections. -/
theorem fiberMap_toSpec (f : X ⟶ S) (U : EtaleNeighborhood S s) :
    fiberMap f U ≫ f.fiberToSpecResidueField (U.toBase U.point) =
      (pullback.snd f U.toBase).fiberToSpecResidueField U.point ≫
        Spec.map (U.toBase.residueFieldMap U.point) :=
  (fiberMap_isPullback f U).w

/-- Elementarity supplies the residue-field isomorphism, hence the fibre map is an iso. -/
theorem isIso_fiberMap (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) : IsIso (fiberMap f U) := by
  letI : IsIso (U.toBase.residueFieldMap U.point) :=
    (EtaleNeighborhood.isElementary_iff U).mp hU
  letI : IsIso (Spec.map (U.toBase.residueFieldMap U.point)) := inferInstance
  exact (fiberMap_isPullback f U).isIso_fst_of_isIso

/-- Equality transport between base points preserves the original fibre embedding. -/
theorem fiberCast_fiberι (f : X ⟶ S) {s t : S} (e : s = t) :
    (eqToIso (congrArg f.fiber e)).hom ≫ f.fiberι t = f.fiberι s := by
  cases e
  simp

/-- The actual elementary base-change fibre is isomorphic to the literal fibre at `s`. -/
def fiberIso (f : X ⟶ S) (U : EtaleNeighborhood S s) (hU : U.IsElementary) :
    (pullback.snd f U.toBase).fiber U.point ≅ f.fiber s := by
  letI : IsIso (fiberMap f U) := isIso_fiberMap f U hU
  exact asIso (fiberMap f U) ≪≫ eqToIso (congrArg f.fiber U.map_point)

/-- The isomorphism commutes with the original `X`-valued fibre embeddings. -/
theorem fiberIso_hom_fiberι (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) :
    (fiberIso f U hU).hom ≫ f.fiberι s =
      (pullback.snd f U.toBase).fiberι U.point ≫ pullback.fst f U.toBase := by
  change (fiberMap f U ≫ (eqToIso (congrArg f.fiber U.map_point)).hom) ≫
    f.fiberι s = _
  rw [Category.assoc, fiberCast_fiberι, fiberMap_fiberι]

/-- The inverse comparison preserves the same projection to `X`. -/
theorem fiberIso_inv_fiberι (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) :
    (fiberIso f U hU).inv ≫
      ((pullback.snd f U.toBase).fiberι U.point ≫ pullback.fst f U.toBase) =
        f.fiberι s := by
  calc
    (fiberIso f U hU).inv ≫
        ((pullback.snd f U.toBase).fiberι U.point ≫ pullback.fst f U.toBase) =
      (fiberIso f U hU).inv ≫ ((fiberIso f U hU).hom ≫ f.fiberι s) :=
        congrArg (fun k => (fiberIso f U hU).inv ≫ k)
          (fiberIso_hom_fiberι f U hU).symm
    _ = f.fiberι s := by simp

/-- Pointwise form of the original projection compatibility. -/
theorem fiberIso_hom_point_to_X (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (a : (pullback.snd f U.toBase).fiber U.point) :
    f.fiberι s ((fiberIso f U hU).hom a) =
      pullback.fst f U.toBase ((pullback.snd f U.toBase).fiberι U.point a) := by
  simpa only [Scheme.Hom.comp_apply] using
    congrArg (fun k : (pullback.snd f U.toBase).fiber U.point ⟶ X => k a)
      (fiberIso_hom_fiberι f U hU)

/-- An original fibre point lifts to the point over the very same original `X` point. -/
theorem fiberIso_inv_point_to_X (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (x : f.fiber s) :
    pullback.fst f U.toBase
      ((pullback.snd f U.toBase).fiberι U.point ((fiberIso f U hU).inv x)) =
        f.fiberι s x := by
  simpa only [Scheme.Hom.comp_apply] using
    congrArg (fun k : f.fiber s ⟶ X => k x) (fiberIso_inv_fiberι f U hU)

/-- Whole Krull dimension of the actual fibres is equal, with no finite-type hypothesis. -/
theorem fiberDimension_eq (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) :
    topologicalKrullDim ((pullback.snd f U.toBase).fiber U.point) =
      topologicalKrullDim (f.fiber s) :=
  (fiberIso f U hU).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq

/-- Local dimension equality at the point carried by the actual fibre isomorphism. -/
theorem fiberLocalDimension_eq (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (a : (pullback.snd f U.toBase).fiber U.point) :
    AffineModules.topologicalKrullDimAt ((pullback.snd f U.toBase).fiber U.point) a =
      AffineModules.topologicalKrullDimAt (f.fiber s) ((fiberIso f U hU).hom a) := by
  simpa only [Scheme.Hom.homeomorph_apply] using
    (AffineModules.topologicalKrullDimAt_eq_of_isOpenEmbedding
      (fiberIso f U hU).hom.homeomorph.isOpenEmbedding a).symm

/-- The local dimension at an original fibre point is preserved at its actual inverse image. -/
theorem fiberLocalDimension_eq_inv (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (x : f.fiber s) :
    AffineModules.topologicalKrullDimAt ((pullback.snd f U.toBase).fiber U.point)
        ((fiberIso f U hU).inv x) =
      AffineModules.topologicalKrullDimAt (f.fiber s) x := by
  simpa only [Scheme.Hom.homeomorph_apply] using
    (AffineModules.topologicalKrullDimAt_eq_of_isOpenEmbedding
      (fiberIso f U hU).inv.homeomorph.isOpenEmbedding x)

/-- The actual pullback point obtained from an original fibre point. -/
def liftedPoint (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (x : f.fiber s) : pullback f U.toBase :=
  (pullback.snd f U.toBase).fiberι U.point ((fiberIso f U hU).inv x)

/-- The chosen pullback point lies over the original point of `X`. -/
theorem liftedPoint_fst (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (x : f.fiber s) :
    pullback.fst f U.toBase (liftedPoint f U hU x) = f.fiberι s x :=
  fiberIso_inv_point_to_X f U hU x

/-- The chosen pullback point lies over the distinguished point of the same neighbourhood. -/
theorem liftedPoint_snd (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (x : f.fiber s) :
    pullback.snd f U.toBase (liftedPoint f U hU x) = U.point := by
  exact ((pullback.snd f U.toBase).fiberHomeo U.point
    ((fiberIso f U hU).inv x)).property

end CodexAIGC.Stacks.ElementaryEtaleFiber431

end

#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberMap
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberMap_isPullback
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberMap_fiberι
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberMap_toSpec
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.isIso_fiberMap
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberCast_fiberι
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberIso
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberIso_hom_fiberι
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberIso_inv_fiberι
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberIso_hom_point_to_X
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberIso_inv_point_to_X
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberDimension_eq
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberLocalDimension_eq
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.fiberLocalDimension_eq_inv
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.liftedPoint
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.liftedPoint_fst
#print axioms CodexAIGC.Stacks.ElementaryEtaleFiber431.liftedPoint_snd
