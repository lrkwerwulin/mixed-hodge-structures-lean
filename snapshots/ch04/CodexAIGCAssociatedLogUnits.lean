import CodexAIGCCommMonoidPushouts
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits

universe u

namespace CodexAIGC.AssociatedLogUnits

variable {M R : Type u} [CommMonoid M] [CommMonoid R]

def unitsPreimage (alpha : M →* R) : Submonoid M where
  carrier := {m | IsUnit (alpha m)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change IsUnit (alpha (a * b))
    simpa only [map_mul] using ha.mul hb

def unitsMap (alpha : M →* R) : unitsPreimage alpha →* Rˣ where
  toFun := fun m => m.property.unit
  map_one' := by
    apply Units.ext
    simp only [IsUnit.unit_spec, OneMemClass.coe_one, map_one, Units.val_one]
  map_mul' := by
    intro a b
    apply Units.ext
    simp only [IsUnit.unit_spec, Submonoid.coe_mul, map_mul, Units.val_mul]

def left (alpha : M →* R) :
    CommMonCat.of (unitsPreimage alpha) ⟶ CommMonCat.of M :=
  CommMonCat.ofHom (unitsPreimage alpha).subtype

def right (alpha : M →* R) :
    CommMonCat.of (unitsPreimage alpha) ⟶ CommMonCat.of Rˣ :=
  CommMonCat.ofHom (unitsMap alpha)

abbrev associatedMonoid (alpha : M →* R) :=
  CommMonoidPushouts.point (left alpha) (right alpha)

def unitInclusion (alpha : M →* R) : Rˣ →* associatedMonoid alpha :=
  (CommMonoidPushouts.inr (left alpha) (right alpha)).hom

def alphaCocone (alpha : M →* R) :
    PushoutCocone (left alpha) (right alpha) :=
  PushoutCocone.mk (CommMonCat.ofHom alpha)
    (CommMonCat.ofHom (Units.coeHom R)) (by
      ext m
      exact m.property.unit_spec.symm)

def associatedAlpha (alpha : M →* R) : associatedMonoid alpha →* R :=
  (CommMonoidPushouts.desc (left alpha) (right alpha) (alphaCocone alpha)).hom

def mk (alpha : M →* R) (m : M) (u : Rˣ) : associatedMonoid alpha :=
  (CommMonoidPushouts.congruence (left alpha) (right alpha)).mk' (m, u)

@[simp] theorem associatedAlpha_mk (alpha : M →* R) (m : M) (u : Rˣ) :
    associatedAlpha alpha (mk alpha m u) = alpha m * (u : R) := rfl

@[simp] theorem associatedAlpha_unitInclusion (alpha : M →* R) (u : Rˣ) :
    associatedAlpha alpha (unitInclusion alpha u) = (u : R) := by
  change alpha 1 * (u : R) = (u : R)
  simp only [map_one, one_mul]

theorem mk_normal_form (alpha : M →* R) (m : M) (u : Rˣ)
    (hm : IsUnit (alpha m)) :
    mk alpha m u = unitInclusion alpha (hm.unit * u) := by
  have hrel :
      CommMonoidPushouts.inl (left alpha) (right alpha) m =
        CommMonoidPushouts.inr (left alpha) (right alpha) hm.unit :=
    ConcreteCategory.congr_hom
      (CommMonoidPushouts.condition (left alpha) (right alpha)) ⟨m, hm⟩
  change (CommMonoidPushouts.congruence (left alpha) (right alpha)).mk' (m, u) = _
  rw [CommMonoidPushouts.quotient_pair, hrel]
  exact (map_mul (unitInclusion alpha) hm.unit u).symm

/-- Every quotient class whose image is a unit has the canonical unit representative. -/
theorem unit_normal_form (alpha : M →* R) (q : associatedMonoid alpha)
    (hq : IsUnit (associatedAlpha alpha q)) :
    q = unitInclusion alpha hq.unit := by
  revert hq
  refine Con.induction_on q ?_
  rintro ⟨m, u⟩ hq
  change IsUnit (alpha m * (u : R)) at hq
  have hm : IsUnit (alpha m) := isUnit_of_mul_isUnit_left hq
  have hu : hm.unit * u = hq.unit := by
    apply Units.ext
    simp only [Units.val_mul, IsUnit.unit_spec]
  exact (mk_normal_form alpha m u hm).trans (congrArg (unitInclusion alpha) hu)

/-- The inverse image of the units in the actual quotient pushout. -/
def associatedUnits (alpha : M →* R) : Submonoid (associatedMonoid alpha) :=
  unitsPreimage (associatedAlpha alpha)

def unitsComparison (alpha : M →* R) : associatedUnits alpha →* Rˣ :=
  unitsMap (associatedAlpha alpha)

def unitsLift (alpha : M →* R) : Rˣ →* associatedUnits alpha where
  toFun := fun u => ⟨unitInclusion alpha u, by
    change IsUnit (associatedAlpha alpha (unitInclusion alpha u))
    rw [associatedAlpha_unitInclusion]
    exact u.isUnit⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (unitInclusion alpha)
  map_mul' := by
    intro u v
    apply Subtype.ext
    exact map_mul (unitInclusion alpha) u v

@[simp] theorem unitsComparison_lift (alpha : M →* R) (u : Rˣ) :
    unitsComparison alpha (unitsLift alpha u) = u := by
  apply Units.ext
  change (unitsLift alpha u).property.unit.val = u.val
  rw [IsUnit.unit_spec]
  exact associatedAlpha_unitInclusion alpha u

@[simp] theorem unitsLift_comparison (alpha : M →* R) (q : associatedUnits alpha) :
    unitsLift alpha (unitsComparison alpha q) = q := by
  apply Subtype.ext
  exact (unit_normal_form alpha q.val q.property).symm

/-- The log units condition holds for the genuine pointwise pushout. -/
def unitsEquiv (alpha : M →* R) : associatedUnits alpha ≃* Rˣ where
  toFun := unitsComparison alpha
  invFun := unitsLift alpha
  left_inv := unitsLift_comparison alpha
  right_inv := unitsComparison_lift alpha
  map_mul' := map_mul (unitsComparison alpha)

theorem unitsComparison_bijective (alpha : M →* R) :
    Function.Bijective (unitsComparison alpha) :=
  (unitsEquiv alpha).bijective

theorem normal_form_of_value (alpha : M →* R) (q : associatedMonoid alpha)
    (u : Rˣ) (h : associatedAlpha alpha q = (u : R)) :
    q = unitInclusion alpha u := by
  have hq : IsUnit (associatedAlpha alpha q) := h.symm ▸ u.isUnit
  have hu : hq.unit = u := Units.ext (hq.unit_spec.trans h)
  exact (unit_normal_form alpha q hq).trans (congrArg (unitInclusion alpha) hu)

/-- The units square of the genuine pushout is a categorical pullback. -/
theorem units_isPullback (alpha : M →* R) :
    IsPullback (CommMonCat.ofHom (unitInclusion alpha))
      (𝟙 (CommMonCat.of Rˣ)) (CommMonCat.ofHom (associatedAlpha alpha))
      (CommMonCat.ofHom (Units.coeHom R)) := by
  have comm :
      CommMonCat.ofHom (unitInclusion alpha) ≫
          CommMonCat.ofHom (associatedAlpha alpha) =
        𝟙 (CommMonCat.of Rˣ) ≫ CommMonCat.ofHom (Units.coeHom R) := by
    ext u
    exact associatedAlpha_unitInclusion alpha u
  apply IsPullback.of_isLimit
    (c := PullbackCone.mk (CommMonCat.ofHom (unitInclusion alpha))
      (𝟙 (CommMonCat.of Rˣ)) comm)
  refine PullbackCone.IsLimit.mk comm (fun s => s.snd) ?_ ?_ ?_
  · intro s
    ext x
    have hx := ConcreteCategory.congr_hom s.condition x
    change associatedAlpha alpha (s.fst x) = ((s.snd x : Rˣ) : R) at hx
    exact (normal_form_of_value alpha (s.fst x) (s.snd x) hx).symm
  · intro s
    exact Category.comp_id s.snd
  · intro s m hm hn
    simpa only [Category.comp_id] using hn

end CodexAIGC.AssociatedLogUnits

#print axioms CodexAIGC.AssociatedLogUnits.unit_normal_form
#print axioms CodexAIGC.AssociatedLogUnits.unitsEquiv
#print axioms CodexAIGC.AssociatedLogUnits.unitsComparison_bijective
#print axioms CodexAIGC.AssociatedLogUnits.units_isPullback
