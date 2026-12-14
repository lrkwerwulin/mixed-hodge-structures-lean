import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u

namespace CodexAIGC.CommMonoidPushouts

variable {A B C : CommMonCat.{u}} (f : A ⟶ B) (g : A ⟶ C)

/-- The relations identify the two images of each element of the common monoid. -/
def relation (x y : B × C) : Prop :=
  ∃ a : A, x = (f a, 1) ∧ y = (1, g a)

def congruence : Con (B × C) := conGen (relation f g)

def point : CommMonCat.{u} := CommMonCat.of (congruence f g).Quotient

def inl : B ⟶ point f g :=
  CommMonCat.ofHom ((congruence f g).mk'.comp (MonoidHom.inl B C))

def inr : C ⟶ point f g :=
  CommMonCat.ofHom ((congruence f g).mk'.comp (MonoidHom.inr B C))

theorem condition : f ≫ inl f g = g ≫ inr f g := by
  ext a
  apply (congruence f g).eq.mpr
  exact Con.le_conGen _ _ ⟨a, rfl, rfl⟩

def cocone : PushoutCocone f g :=
  PushoutCocone.mk (inl f g) (inr f g) (condition f g)

def desc (s : PushoutCocone f g) : point f g ⟶ s.pt :=
  CommMonCat.ofHom ((congruence f g).lift (s.inl.hom.coprod s.inr.hom) (by
    apply Con.conGen_le.mpr
    rintro x y ⟨a, rfl, rfl⟩
    change s.inl (f a) * s.inr 1 = s.inl 1 * s.inr (g a)
    simpa only [map_one, mul_one, one_mul, CommMonCat.comp_apply] using
      ConcreteCategory.congr_hom s.condition a))

theorem inl_desc (s : PushoutCocone f g) :
    inl f g ≫ desc f g s = s.inl := by
  ext b
  change s.inl b * s.inr 1 = s.inl b
  simp only [map_one, mul_one]

theorem inr_desc (s : PushoutCocone f g) :
    inr f g ≫ desc f g s = s.inr := by
  ext c
  change s.inl 1 * s.inr c = s.inr c
  simp only [map_one, one_mul]

theorem quotient_pair (b : B) (c : C) :
    (congruence f g).mk' (b, c) = inl f g b * inr f g c := by
  change (congruence f g).mk' (b, c) =
    (congruence f g).mk' (b, 1) * (congruence f g).mk' (1, c)
  rw [← map_mul]
  simp only [Prod.mk_mul_mk, mul_one, one_mul]

def isColimit : IsColimit (cocone f g) :=
  PushoutCocone.IsColimit.mk _
    (desc f g) (inl_desc f g) (inr_desc f g) (by
      intro s m hl hr
      ext x
      refine Con.induction_on x ?_
      rintro ⟨b, c⟩
      have hleft := ConcreteCategory.congr_hom hl b
      have hright := ConcreteCategory.congr_hom hr c
      simp only [CommMonCat.comp_apply] at hleft hright
      calc
        m ((congruence f g).mk' (b, c)) =
            m (inl f g b) * m (inr f g c) := by rw [quotient_pair, map_mul]
        _ = s.inl b * s.inr c := by rw [hleft, hright]
        _ = desc f g s ((congruence f g).mk' (b, c)) := rfl)

instance hasPushout : HasPushout f g :=
  HasColimit.mk ⟨cocone f g, isColimit f g⟩

instance hasPushouts : HasPushouts CommMonCat.{u} :=
  hasPushouts_of_hasColimit_span CommMonCat.{u}

end CodexAIGC.CommMonoidPushouts
#print axioms CodexAIGC.CommMonoidPushouts.isColimit
#print axioms CodexAIGC.CommMonoidPushouts.hasPushouts
