import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Balanced

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.ImageSubobjectStage

variable {A B : Type*} [Category* A] [Category* B]
variable [HasImages A] [HasEqualizers A] [Balanced A]

def lift {X K : A} (P : Subobject X) (k : K ⟶ X)
    (hP : P = imageSubobject k) : K ⟶ (P : A) :=
  factorThruImageSubobject k ≫ (Subobject.isoOfEq (imageSubobject k) P hP.symm).hom

theorem lift_arrow {X K : A} (P : Subobject X) (k : K ⟶ X)
    (hP : P = imageSubobject k) : lift P k hP ≫ P.arrow = k := by
  dsimp only [lift, Subobject.isoOfEq]
  rw [Category.assoc, Subobject.ofLE_arrow]
  exact imageSubobject_arrow_comp k

theorem lift_isIso {X K : A} (P : Subobject X) (k : K ⟶ X) [Mono k]
    (hP : P = imageSubobject k) : IsIso (lift P k hP) := by
  letI : Mono (lift P k hP) := mono_of_mono_fac (lift_arrow P k hP)
  letI : Epi (lift P k hP) := by dsimp only [lift]; infer_instance
  exact isIso_of_mono_of_epi _

/-- A functor image of a genuine monomorphic stage, transported to a
specified subobject through its actual comparison isomorphism. -/
def map (F : A ⥤ B) {X K : A} (P : Subobject X) (k : K ⟶ X)
    (hP : P = imageSubobject k) (Q : Subobject (F.obj X))
    (e : (Q : B) ≅ F.obj (P : A)) : F.obj K ⟶ (Q : B) :=
  F.map (lift P k hP) ≫ e.inv

theorem map_arrow (F : A ⥤ B) {X K : A} (P : Subobject X) (k : K ⟶ X)
    (hP : P = imageSubobject k) (Q : Subobject (F.obj X))
    (e : (Q : B) ≅ F.obj (P : A))
    (he : e.inv ≫ Q.arrow = F.map P.arrow) :
    map F P k hP Q e ≫ Q.arrow = F.map k := by
  dsimp only [map]
  rw [Category.assoc, he, ← F.map_comp, lift_arrow]

theorem map_isIso (F : A ⥤ B) {X K : A} (P : Subobject X) (k : K ⟶ X) [Mono k]
    (hP : P = imageSubobject k) (Q : Subobject (F.obj X))
    (e : (Q : B) ≅ F.obj (P : A)) : IsIso (map F P k hP Q e) := by
  letI : IsIso (lift P k hP) := lift_isIso P k hP
  dsimp only [map]
  infer_instance

end CodexAIGC.ImageSubobjectStage

#print axioms CodexAIGC.ImageSubobjectStage.lift_isIso
#print axioms CodexAIGC.ImageSubobjectStage.map_arrow
#print axioms CodexAIGC.ImageSubobjectStage.map_isIso
