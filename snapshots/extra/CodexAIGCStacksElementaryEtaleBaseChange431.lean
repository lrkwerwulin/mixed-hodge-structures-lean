/-
CodexAIGC: elementarity of the actual base-change projection.
The residue-field isomorphism is proved from the actual native scheme-theoretic fibre
comparison and its original projection equation, without a target-isomorphism assumption.
-/
import CodexAIGCStacksElementaryEtaleFiber431
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

namespace CodexAIGC.Stacks.ElementaryEtaleBaseChange431

/-- A stalk-surjective morphism induces an isomorphism of the actual residue fields.
Injectivity is the field-map property; surjectivity uses the actual stalk and residue maps. -/
theorem residueFieldMap_isIso_of_surjectiveOnStalks
    {X Y : Scheme.{u}} (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    IsIso (f.residueFieldMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective (f.residueFieldMap x)).mpr
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  intro a
  obtain ⟨s, rfl⟩ := X.residue_surjective x a
  obtain ⟨b, hb⟩ := f.stalkMap_surjective x s
  refine ⟨Y.residue (f x) b, ?_⟩
  have h := congrArg (fun k : Y.presheaf.stalk (f x) ⟶ X.residueField x => k b)
    (Scheme.residue_residueFieldMap f x)
  exact h.trans (congrArg (X.residue x) hb)

/-- An elementary neighbourhood remains residue-field trivial at every actual pullback
point lying over its distinguished point. The proof cancels the two fibre embeddings
from the actual fibre-isomorphism projection equation. -/
theorem isIso_residueFieldMap_pullback_fst
    {X S : Scheme.{u}} {s : S} (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (z : pullback f U.toBase)
    (hz : pullback.snd f U.toBase z = U.point) :
    IsIso ((pullback.fst f U.toBase).residueFieldMap z) := by
  let a : (pullback.snd f U.toBase).fiber U.point :=
    ((pullback.snd f U.toBase).fiberHomeo U.point).symm ⟨z, hz⟩
  have ha : (pullback.snd f U.toBase).fiberι U.point a = z :=
    (pullback.snd f U.toBase).fiberι_fiberHomeo_symm U.point ⟨z, hz⟩
  letI : IsIso (((pullback.snd f U.toBase).fiberι U.point).residueFieldMap a) :=
    residueFieldMap_isIso_of_surjectiveOnStalks _ a
  have hcomp : IsIso (((pullback.snd f U.toBase).fiberι U.point ≫
      pullback.fst f U.toBase).residueFieldMap a) := by
    rw [← ElementaryEtaleFiber431.fiberIso_hom_fiberι f U hU]
    rw [Scheme.residueFieldMap_comp]
    letI : IsIso ((f.fiberι s).residueFieldMap
        ((ElementaryEtaleFiber431.fiberIso f U hU).hom a)) :=
      residueFieldMap_isIso_of_surjectiveOnStalks _ _
    infer_instance
  rw [Scheme.residueFieldMap_comp] at hcomp
  letI : IsIso ((pullback.fst f U.toBase).residueFieldMap
      ((pullback.snd f U.toBase).fiberι U.point a) ≫
      ((pullback.snd f U.toBase).fiberι U.point).residueFieldMap a) := hcomp
  have hfst : IsIso ((pullback.fst f U.toBase).residueFieldMap
      ((pullback.snd f U.toBase).fiberι U.point a)) :=
    IsIso.of_isIso_comp_right _ _
  exact ((pullback.fst f U.toBase).isIso_residueFieldMap_congr ha).mp hfst

/-- Pointwise form for an actual étale morphism and its original distinguished point. -/
theorem isIso_residueFieldMap_pullback_fst_of_isIso
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [Etale g]
    (y : Y) (hg : IsIso (g.residueFieldMap y)) (z : pullback f g)
    (hz : pullback.snd f g z = y) :
    IsIso ((pullback.fst f g).residueFieldMap z) := by
  let U : EtaleNeighborhood S (g y) := EtaleNeighborhood.ofEtale g y
  have hU : U.IsElementary := (EtaleNeighborhood.isElementary_iff U).mpr hg
  exact isIso_residueFieldMap_pullback_fst f U hU z hz

/-- The conclusion holds for the given projection of any actual cartesian square,
without replacing its original scheme or point by the chosen categorical pullback. -/
theorem isIso_residueFieldMap_fst_of_isPullback
    {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) [Etale g]
    (y : Y) (hg : IsIso (g.residueFieldMap y)) (p : P) (hp : snd p = y) :
    IsIso (fst.residueFieldMap p) := by
  let e : P ≅ pullback f g := h.isoPullback
  have hy : pullback.snd f g (e.hom p) = y := by
    change (e.hom ≫ pullback.snd f g) p = y
    rw [h.isoPullback_hom_snd]
    exact hp
  letI : IsIso ((pullback.fst f g).residueFieldMap (e.hom p)) :=
    isIso_residueFieldMap_pullback_fst_of_isIso f g y hg (e.hom p) hy
  have hc : IsIso ((e.hom ≫ pullback.fst f g).residueFieldMap p) := by
    rw [Scheme.residueFieldMap_comp]
    infer_instance
  change IsIso ((h.isoPullback.hom ≫ pullback.fst f g).residueFieldMap p) at hc
  rw [h.isoPullback_hom_fst] at hc
  exact hc

/-- The actual lifted point supplied by the fibre comparison defines an étale neighbourhood
of the original point of X, with original pullback scheme and first projection. -/
def liftedNeighbourhood
    {X S : Scheme.{u}} {s : S} (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (x : f.fiber s) : EtaleNeighborhood X (f.fiberι s x) where
  scheme := pullback f U.toBase
  point := ElementaryEtaleFiber431.liftedPoint f U hU x
  toBase := pullback.fst f U.toBase
  map_point := ElementaryEtaleFiber431.liftedPoint_fst f U hU x

/-- The same actual lifted neighbourhood is elementary; this is a proved conclusion. -/
theorem liftedNeighbourhood_isElementary
    {X S : Scheme.{u}} {s : S} (f : X ⟶ S) (U : EtaleNeighborhood S s)
    (hU : U.IsElementary) (x : f.fiber s) :
    (liftedNeighbourhood f U hU x).IsElementary := by
  rw [EtaleNeighborhood.isElementary_iff]
  exact isIso_residueFieldMap_pullback_fst f U hU
    (ElementaryEtaleFiber431.liftedPoint f U hU x)
    (ElementaryEtaleFiber431.liftedPoint_snd f U hU x)

end CodexAIGC.Stacks.ElementaryEtaleBaseChange431

end

#print axioms CodexAIGC.Stacks.ElementaryEtaleBaseChange431.residueFieldMap_isIso_of_surjectiveOnStalks
#print axioms CodexAIGC.Stacks.ElementaryEtaleBaseChange431.isIso_residueFieldMap_pullback_fst
#print axioms CodexAIGC.Stacks.ElementaryEtaleBaseChange431.isIso_residueFieldMap_pullback_fst_of_isIso
#print axioms CodexAIGC.Stacks.ElementaryEtaleBaseChange431.isIso_residueFieldMap_fst_of_isPullback
#print axioms CodexAIGC.Stacks.ElementaryEtaleBaseChange431.liftedNeighbourhood
#print axioms CodexAIGC.Stacks.ElementaryEtaleBaseChange431.liftedNeighbourhood_isElementary
