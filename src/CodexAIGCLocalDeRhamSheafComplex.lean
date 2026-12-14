import CodexAIGCLocalDifferentialFormSheaf

/-! The actual de Rham complex in the native category of real-module
sheaves on a normed space. Naturality and square zero come from the
actual domain exterior derivative and its pullback laws. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance formSheafPreadditive :
    Preadditive (TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of E)) :=
  inferInstanceAs (Preadditive
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of E)) (ModuleCat.{u} ℝ)))

def formSheafDifferential (n : ℕ) :
    differentialFormSheaf (E := E) n ⟶ differentialFormSheaf (E := E) (n+1) :=
  ObjectProperty.homMk
    { app := fun U => (deRhamComplexOn U.unop.isOpen).d n (n+1)
      naturality := fun _ _ f => (deRhamPresheaf.map f).comm n (n+1) }

theorem formSheafDifferential_squared (n : ℕ) :
    formSheafDifferential (E := E) n ≫ formSheafDifferential (E := E) (n+1) = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change (deRhamComplexOn U.unop.isOpen).d n (n+1) ≫
    (deRhamComplexOn U.unop.isOpen).d (n+1) (n+1+1) = 0
  exact (deRhamComplexOn U.unop.isOpen).d_comp_d n (n+1) (n+1+1)

def deRhamSheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of E)) ℕ :=
  CochainComplex.of (differentialFormSheaf (E := E))
    (formSheafDifferential (E := E)) (formSheafDifferential_squared (E := E))

end CodexAIGC.MixedHodge.LocalDifferentialForms
