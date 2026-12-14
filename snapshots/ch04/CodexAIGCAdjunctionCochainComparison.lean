import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.AdjunctionCochainComparison

universe u v w z

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
  [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- The literal cochain adjunction given by the original degreewise unit and counit. -/
def adj (a : F ⊣ G) :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) where
  unit :=
    { app K :=
        { f n := a.unit.app (K.X n)
          comm' := fun i j _ => (a.unit.naturality (K.d i j)).symm }
      naturality := by
        intro K L v
        apply HomologicalComplex.hom_ext
        intro n
        exact a.unit.naturality (v.f n) }
  counit :=
    { app K :=
        { f n := a.counit.app (K.X n)
          comm' := fun i j _ => (a.counit.naturality (K.d i j)).symm }
      naturality := by
        intro K L v
        apply HomologicalComplex.hom_ext
        intro n
        exact a.counit.naturality (v.f n) }
  left_triangle_components K := by
    apply HomologicalComplex.hom_ext
    intro n
    exact a.left_triangle_components (K.X n)
  right_triangle_components K := by
    apply HomologicalComplex.hom_ext
    intro n
    exact a.right_triangle_components (K.X n)

/-- A quasi-isomorphism after the right adjoint is a quasi-isomorphism
whenever the left adjoint is exact and the counit is invertible. -/
theorem quasiIso_of_map (a : F ⊣ G) [F.PreservesHomology]
    (hc : ∀ X : D, IsIso (a.counit.app X))
    {K L : CochainComplex D ℤ} (u : K ⟶ L)
    (hQ : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map u)) :
    QuasiIso u := by
  let F' := F.mapHomologicalComplex (.up ℤ)
  let G' := G.mapHomologicalComplex (.up ℤ)
  let e := (adj a).counit
  letI (J : CochainComplex D ℤ) (n : ℤ) : IsIso ((e.app J).f n) := hc (J.X n)
  letI (J : CochainComplex D ℤ) : IsIso (e.app J) :=
    HomologicalComplex.Hom.isIso_of_components (e.app J)
  letI : QuasiIso (G'.map u) := hQ
  letI : QuasiIso (F'.map (G'.map u)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (G'.map u) F
  have hNat : F'.map (G'.map u) ≫ e.app L = e.app K ≫ u := e.naturality u
  letI : QuasiIso (e.app K ≫ u) := by
    rw [← hNat]
    infer_instance
  exact quasiIso_of_comp_left (e.app K) u

#print axioms adj
#print axioms quasiIso_of_map

end CodexAIGC.AdjunctionCochainComparison
