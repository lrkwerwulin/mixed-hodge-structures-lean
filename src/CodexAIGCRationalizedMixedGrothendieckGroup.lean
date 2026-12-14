import CodexAIGCFieldMixedGrothendieckGroup
import CodexAIGCRationalizedPureGrothendieckClass

/-! K0 of the actual original finite R mixed Hodge modules, including
torsion, with rationalization and the canonical pure class over K=R⊗Z Q.
The target is hs_K; no literal hs_R comparison is asserted. -/
noncomputable section
universe u v
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable (R : Subring ℝ) [IsNoetherianRing R]
  (K : Type v) [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] (e : K ≃ₐ[R] R ⊗[ℤ] ℚ)

abbrev RationalizedMixedGrothendieckGroup :=
  PresentedGrothendieckGroup (RationalizedMixedHodgeCat.{u} R K e)
    (RationalizedMixedHodgeCat.ShortExactData R K e)

namespace RationalizedMixedGrothendieckGroup
abbrev objectClass (X : RationalizedMixedHodgeCat.{u} R K e) :
    RationalizedMixedGrothendieckGroup.{u} R K e :=
  PresentedGrothendieckGroup.objectClass _
    (RationalizedMixedHodgeCat.ShortExactData R K e) X

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem objectClass_iso {X Y : RationalizedMixedHodgeCat.{u} R K e} (i : X ≅ Y) :
    objectClass R K e X = objectClass R K e Y :=
  PresentedGrothendieckGroup.objectClass_iso _ _ i

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem objectClass_shortExact {X Y Z : RationalizedMixedHodgeCat.{u} R K e}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : RationalizedMixedHodgeCat.ShortExactData R K e f g) :
    objectClass R K e Y = objectClass R K e X + objectClass R K e Z :=
  PresentedGrothendieckGroup.objectClass_shortExact _ _ f g h

def fieldInvariant : PresentedGrothendieckGroup.AdditiveInvariant
    (RationalizedMixedHodgeCat.{u} R K e)
    (RationalizedMixedHodgeCat.ShortExactData R K e)
    (FieldMixedGrothendieckGroup.{max u v} K) where
  value X := FieldMixedGrothendieckGroup.objectClass K
    (RationalizedMixedHodgeCat.fieldObject R K e X)
  iso i := FieldMixedGrothendieckGroup.objectClass_iso K
    ((RationalizedMixedHodgeCat.fieldFunctor R K e).mapIso i)
  shortExact f g h := FieldMixedGrothendieckGroup.objectClass_shortExact K _ _
    (RationalizedMixedHodgeCat.fieldFunctor_shortExact R K e f g h)

def fieldHom : RationalizedMixedGrothendieckGroup.{u} R K e →+
    FieldMixedGrothendieckGroup.{max u v} K :=
  PresentedGrothendieckGroup.lift _ _ (fieldInvariant R K e)

omit [IsNoetherianRing R] [IsScalarTower R K ℂ] in
@[simp] theorem fieldHom_objectClass (X : RationalizedMixedHodgeCat.{u} R K e) :
    fieldHom R K e (objectClass R K e X) = FieldMixedGrothendieckGroup.objectClass K
      (RationalizedMixedHodgeCat.fieldObject R K e X) :=
  PresentedGrothendieckGroup.lift_objectClass _ _ _ X

def pureClassHom : RationalizedMixedGrothendieckGroup.{u} R K e →+
    CoefficientPureGrothendieckGroup.{max u v} K :=
  (FieldMixedGrothendieckGroup.pureClassHom K).comp (fieldHom R K e)

omit [IsNoetherianRing R] [IsScalarTower R K ℂ] in
@[simp] theorem pureClassHom_objectClass (X : RationalizedMixedHodgeCat.{u} R K e) :
    pureClassHom R K e (objectClass R K e X) =
      RationalizedMixedHodgeCat.fieldPureGrothendieckClass R K e X := by
  rw [pureClassHom, AddMonoidHom.comp_apply, fieldHom_objectClass,
    FieldMixedGrothendieckGroup.pureClassHom_objectClass]
  rfl

end RationalizedMixedGrothendieckGroup
end CodexAIGC.MixedHodge
