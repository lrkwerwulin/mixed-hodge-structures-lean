import CodexAIGCRingSheafificationRepresentatives
import CodexAIGCRingContinuousOpenCochains
import Mathlib.Topology.Sheaves.Functors

/-! Actual cross-space continuous-cochain sheaf pullback, selected by the
sheafification adjunction and its genuine presheaf-unit formula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open ContinuousSingular
variable (R : Type) [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)

def continuousOpenDomainMap (U : Opens Y) :
    TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨f x.val, x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private abbrev pushP := TopCat.Presheaf.pushforward (ModuleCat.{0} R) f
private abbrev a (T : TopCat.{0}) :=
  sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat.{0} R)
private abbrev P (T : TopCat.{0}) := continuousCochainPresheafComplex R T
private abbrev L (T : TopCat.{0}) := continuousCochainSheafComplex R T

def continuousPullbackPresheafDegree (n : ℕ) :
    (P R Y).X n ⟶ (pushP R f).obj ((P R X).X n) where
  app U := ((continuousCochainFunctor R).map (continuousOpenDomainMap f U.unop).op).f n
  naturality := by
    intro U V i
    let F := continuousCochainFunctor R
    have h : F.map ((Opens.toTopCat Y).map i.unop).op ≫
        F.map (continuousOpenDomainMap f V.unop).op =
      F.map (continuousOpenDomainMap f U.unop).op ≫
        F.map ((Opens.toTopCat X).map ((Opens.map f).map i.unop)).op := by
      rw [← F.map_comp, ← F.map_comp]
      congr 1
    exact congrArg (fun q => q.f n) h

theorem continuousPullbackPresheafDegree_comm (i j : ℕ) :
    continuousPullbackPresheafDegree R f i ≫ (pushP R f).map ((P R X).d i j) =
      (P R Y).d i j ≫ continuousPullbackPresheafDegree R f j := by
  apply NatTrans.ext
  funext U
  exact ((continuousCochainFunctor R).map (continuousOpenDomainMap f U.unop).op).comm i j

private def η (T : TopCat.{0}) (n : ℕ) : (P R T).X n ⟶ ((L R T).X n).obj :=
  (a R T).unit.app ((P R T).X n)

private theorem eta_d (T : TopCat.{0}) (i j : ℕ) :
    (P R T).d i j ≫ η R T j = η R T i ≫ ((L R T).d i j).hom :=
  (a R T).unit.naturality ((P R T).d i j)

private theorem continuous_eq_of_unit_comp
    (Q : TopCat.Presheaf (ModuleCat.{0} R) Y) (B : TopCat.Sheaf (ModuleCat.{0} R) Y)
    {v w : (presheafToSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R)).obj Q ⟶ B}
    (h : (a R Y).unit.app Q ≫ v.hom = (a R Y).unit.app Q ≫ w.hom) : v = w :=
  ((a R Y).homEquiv Q B).injective (by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact h)

def continuousPullbackSheafDegree (n : ℕ) :
    (L R Y).X n ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj ((L R X).X n) :=
  ((a R Y).homEquiv ((P R Y).X n)
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj ((L R X).X n))).symm
      (continuousPullbackPresheafDegree R f n ≫ (pushP R f).map (η R X n))

theorem continuousPullbackSheafDegree_unit (n : ℕ) :
    η R Y n ≫ (continuousPullbackSheafDegree R f n).hom =
      continuousPullbackPresheafDegree R f n ≫ (pushP R f).map (η R X n) := by
  have h := ((a R Y).homEquiv ((P R Y).X n)
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj ((L R X).X n))).apply_symm_apply
      (continuousPullbackPresheafDegree R f n ≫ (pushP R f).map (η R X n))
  rw [Adjunction.homEquiv_unit] at h
  exact h

local instance : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).Additive :=
  Functor.additive_of_preserves_binary_products _

def continuousPullbackSheafMap :
    L R Y ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).mapHomologicalComplex (.up ℕ)).obj
      (L R X) :=
  CochainComplex.ofHom (continuousPullbackSheafDegree R f) (by
    intro n
    apply continuous_eq_of_unit_comp R ((P R Y).X n)
    change η R Y n ≫ ((continuousPullbackSheafDegree R f n).hom ≫
        (pushP R f).map ((L R X).d n (n+1)).hom) =
      η R Y n ≫ (((L R Y).d n (n+1)).hom ≫ (continuousPullbackSheafDegree R f (n+1)).hom)
    rw [← Category.assoc, continuousPullbackSheafDegree_unit, Category.assoc,
      ← Functor.map_comp, ← eta_d]
    simp only [Functor.map_comp, ← Category.assoc]
    rw [continuousPullbackPresheafDegree_comm, Category.assoc,
      ← continuousPullbackSheafDegree_unit, ← Category.assoc, eta_d])

theorem continuousPullbackSheafMap_f (n : ℕ) :
    (continuousPullbackSheafMap R f).f n = continuousPullbackSheafDegree R f n := rfl

theorem continuousPullbackSheafMap_unit (n : ℕ) (U : Opens Y) :
    (toSheafify (Opens.grothendieckTopology Y) ((P R Y).X n)).app (op U) ≫
        ((continuousPullbackSheafMap R f).f n).hom.app (op U) =
      ((continuousCochainFunctor R).map (continuousOpenDomainMap f U).op).f n ≫
        (toSheafify (Opens.grothendieckTopology X) ((P R X).X n)).app
          (op ((Opens.map f).obj U)) :=
  congrArg (fun q => q.app (op U)) (continuousPullbackSheafDegree_unit R f n)

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousPullbackPresheafDegree_comm
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousPullbackSheafDegree_unit
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousPullbackSheafMap
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousPullbackSheafMap_unit
