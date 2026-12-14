import CodexAIGCSubcomplexOfDegreeSubobjects

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.CanonicalToDegreeFull

theorem le {A : Type*} [Category A] [Abelian A] {C : CochainComplex A ℤ}
    (m : ℤ) (K L : Subobject C)
    (hK : SubcomplexOfDegreeSubobjects.CanonicalCondition C m K)
    (hL : ∀ n : ℤ, n ≤ m → IsIso (L.arrow.f n)) : K ≤ L := by
  apply SubcomplexOfDegreeSubobjects.le_of_component_le
  intro n
  by_cases hn : n ≤ m
  · letI := hL n hn
    rw [imageSubobject_mono (L.arrow.f n),Subobject.mk_eq_top_of_isIso (L.arrow.f n)]
    exact le_top
  · rw [(hK n).2.2 (by omega) |>.eq_of_src (K.arrow.f n) 0,imageSubobject_zero]
    exact bot_le

theorem component_full {A : Type*} [Category A] [Abelian A]
    {K C : CochainComplex A ℤ} (u : K ⟶ C) [Mono u] (i : ℤ) {B : A} (e : C.X i ≅ B)
    (h : imageSubobject (u.f i ≫ e.hom) = ⊤) : IsIso (u.f i) := by
  haveI : Mono (u.f i) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval A (ComplexShape.up ℤ) i).map u))
  haveI : IsIso (u.f i ≫ e.hom) := SubcomplexOfDegreeSubobjects.isIso_of_image_top _ h
  exact IsIso.of_isIso_comp_right (u.f i) e.hom

end CodexAIGC.CanonicalToDegreeFull
