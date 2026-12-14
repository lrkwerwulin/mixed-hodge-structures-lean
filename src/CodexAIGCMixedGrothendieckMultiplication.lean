import CodexAIGCMixedGrothendieckRing
import Mathlib.RingTheory.Flat.Basic

/-! Tensor exactness and multiplication on the actual short-exact Grothendieck group. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedHodgeCat

theorem ShortExactData.tensorLeft {X Y Z : MixedHodgeCat.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExactData f g) (T : MixedHodgeCat.{u}) :
    ShortExactData (X := tensorObject T X) (Y := tensorObject T Y) (Z := tensorObject T Z) ((MixedHodgeMorphism.id T.hodge).tensor f)
      ((MixedHodgeMorphism.id T.hodge).tensor g) where
  injective := Module.Flat.lTensor_preserves_injective_linearMap f.linear h.injective
  exact := Module.Flat.lTensor_exact T.carrier h.exact
  surjective := LinearMap.lTensor_surjective T.carrier h.surjective

theorem ShortExactData.tensorRight {X Y Z : MixedHodgeCat.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExactData f g) (T : MixedHodgeCat.{u}) :
    ShortExactData (X := tensorObject X T) (Y := tensorObject Y T) (Z := tensorObject Z T) (f.tensor (MixedHodgeMorphism.id T.hodge))
      (g.tensor (MixedHodgeMorphism.id T.hodge)) where
  injective := Module.Flat.rTensor_preserves_injective_linearMap f.linear h.injective
  exact := Module.Flat.rTensor_exact T.carrier h.exact
  surjective := LinearMap.rTensor_surjective T.carrier h.surjective

end MixedHodgeCat
namespace MixedGrothendieckGroup

def tensorLeftInvariant (X : MixedHodgeCat.{u}) : AdditiveInvariant MixedGrothendieckGroup.{u} where
  value Y := objectClass (MixedHodgeCat.tensorObject X Y)
  iso e := objectClass_iso ((MonoidalCategory.tensorLeft X).mapIso e)
  shortExact _ _ h := objectClass_shortExact _ _ (h.tensorLeft X)

def tensorLeft (X : MixedHodgeCat.{u}) : MixedGrothendieckGroup.{u} →+ MixedGrothendieckGroup.{u} :=
  lift (tensorLeftInvariant X)

@[simp] theorem tensorLeft_objectClass (X Y : MixedHodgeCat.{u}) :
    tensorLeft X (objectClass Y) = objectClass (MixedHodgeCat.tensorObject X Y) :=
  lift_objectClass (tensorLeftInvariant X) Y

theorem hom_ext {A : Type*} [AddCommGroup A]
    (f g : MixedGrothendieckGroup.{u} →+ A)
    (h : ∀ X, f (objectClass X) = g (objectClass X)) : f = g := by
  have he : f.comp (QuotientAddGroup.mk' relations) =
      g.comp (QuotientAddGroup.mk' relations) := by
    apply FreeAbelianGroup.lift_ext
    exact h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun he y

def tensorInvariant : AdditiveInvariant
    (MixedGrothendieckGroup.{u} →+ MixedGrothendieckGroup.{u}) where
  value := tensorLeft
  iso e := by
    apply hom_ext
    intro Y
    simp only [tensorLeft_objectClass]
    exact objectClass_iso ((MonoidalCategory.tensorRight Y).mapIso e)
  shortExact _ _ h := by
    apply hom_ext
    intro T
    simp only [tensorLeft_objectClass, AddMonoidHom.add_apply]
    exact objectClass_shortExact _ _ (h.tensorRight T)

/-- Multiplication derived from actual tensor exactness in both arguments. -/
def tensorBilinear : MixedGrothendieckGroup.{u} →+
    (MixedGrothendieckGroup.{u} →+ MixedGrothendieckGroup.{u}) := lift tensorInvariant

@[simp] theorem tensorBilinear_objectClass (X : MixedHodgeCat.{u}) :
    tensorBilinear (objectClass X) = tensorLeft X := lift_objectClass _ _

@[simp] theorem tensorBilinear_objects (X Y : MixedHodgeCat.{u}) :
    tensorBilinear (objectClass X) (objectClass Y) =
      objectClass (MixedHodgeCat.tensorObject X Y) := by simp

end MixedGrothendieckGroup
