import CodexAIGCCoefficientPureTensorFunctors

/-! Tensor multiplication on the already constructed full pure Hodge K0
over a real coefficient field. Both additive descents use actual tensor
exactness; multiplication is not imposed as an extra quotient relation. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace CoefficientPureGrothendieckGroup
variable (K : Type*) [Field K] [Algebra K ℝ]

theorem hom_ext {A : Type*} [AddCommGroup A]
    (f g : CoefficientPureGrothendieckGroup.{u} K →+ A)
    (h : ∀ X, f (objectClass K X) = g (objectClass K X)) : f = g := by
  have he : f.comp (QuotientAddGroup.mk' (relations K)) =
      g.comp (QuotientAddGroup.mk' (relations K)) := by
    apply FreeAbelianGroup.lift_ext
    exact h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun he y

def tensorLeftInvariant (X : CoefficientHodgeCat.{u} K) :
    AdditiveInvariant K (CoefficientPureGrothendieckGroup.{u} K) where
  value Y := objectClass K (CoefficientHodgeCat.tensorObject X Y)
  iso e := objectClass_iso K ((CoefficientHodgeCat.tensorLeftFunctor X).mapIso e)
  shortExact _ _ h := objectClass_shortExact K _ _ (h.tensorLeft X)

def tensorLeft (X : CoefficientHodgeCat.{u} K) :
    CoefficientPureGrothendieckGroup.{u} K →+ CoefficientPureGrothendieckGroup.{u} K :=
  lift K (tensorLeftInvariant K X)

@[simp] theorem tensorLeft_objectClass (X Y : CoefficientHodgeCat.{u} K) :
    tensorLeft K X (objectClass K Y) = objectClass K (CoefficientHodgeCat.tensorObject X Y) :=
  lift_objectClass K (tensorLeftInvariant K X) Y

def tensorInvariant : AdditiveInvariant K
    (CoefficientPureGrothendieckGroup.{u} K →+ CoefficientPureGrothendieckGroup.{u} K) where
  value := tensorLeft K
  iso e := by
    apply hom_ext K
    intro Y
    simp only [tensorLeft_objectClass]
    exact objectClass_iso K ((CoefficientHodgeCat.tensorRightFunctor Y).mapIso e)
  shortExact _ _ h := by
    apply hom_ext K
    intro T
    simp only [tensorLeft_objectClass, AddMonoidHom.add_apply]
    exact objectClass_shortExact K _ _ (h.tensorRight T)

def tensorBilinear : CoefficientPureGrothendieckGroup.{u} K →+
    (CoefficientPureGrothendieckGroup.{u} K →+ CoefficientPureGrothendieckGroup.{u} K) :=
  lift K (tensorInvariant K)

@[simp] theorem tensorBilinear_objectClass (X : CoefficientHodgeCat.{u} K) :
    tensorBilinear K (objectClass K X) = tensorLeft K X := lift_objectClass K _ _

@[simp] theorem tensorBilinear_objects (X Y : CoefficientHodgeCat.{u} K) :
    tensorBilinear K (objectClass K X) (objectClass K Y) =
      objectClass K (CoefficientHodgeCat.tensorObject X Y) := by simp

def product (x y : CoefficientPureGrothendieckGroup.{u} K) :
    CoefficientPureGrothendieckGroup.{u} K := tensorBilinear K x y

@[simp] theorem product_objects (X Y : CoefficientHodgeCat.{u} K) :
    product K (objectClass K X) (objectClass K Y) =
      objectClass K (CoefficientHodgeCat.tensorObject X Y) := tensorBilinear_objects K X Y

theorem product_add_left (x y z : CoefficientPureGrothendieckGroup.{u} K) :
    product K (x+y) z = product K x z + product K y z :=
  DFunLike.congr_fun ((tensorBilinear K).map_add x y) z

theorem product_add_right (x y z : CoefficientPureGrothendieckGroup.{u} K) :
    product K x (y+z) = product K x y + product K x z := (tensorBilinear K x).map_add y z

end CoefficientPureGrothendieckGroup
end CodexAIGC.MixedHodge
