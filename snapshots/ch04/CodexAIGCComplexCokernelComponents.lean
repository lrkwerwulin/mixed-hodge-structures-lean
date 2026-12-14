import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.ComplexCokernelComponents

universe u v w

variable {ι : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasFiniteColimits C] {c : ComplexShape ι}

private theorem composition_zero {A B T : HomologicalComplex C c} {g : A ⟶ B} {r : B ⟶ T}
    (h : g ≫ r = 0) (n : ι) : g.f n ≫ r.f n = 0 :=
  congrArg (fun f => f.f n) h

/-- An isomorphism on each degreewise cokernel identifies the native
cokernel complex with the target. -/
theorem desc_isIso {A B T : HomologicalComplex C c} (g : A ⟶ B) (r : B ⟶ T)
    (h : g ≫ r = 0)
    (hdeg : ∀ n, IsIso (cokernel.desc (g.f n) (r.f n) (composition_zero h n))) :
    IsIso (cokernel.desc g r h) := by
  haveI (n : ι) : IsIso ((cokernel.desc g r h).f n) := by
    let F := HomologicalComplex.eval C c n
    haveI : IsIso (cokernelComparison g F) := inferInstance
    have hcomp : cokernelComparison g F ≫ F.map (cokernel.desc g r h) =
        cokernel.desc (g.f n) (r.f n) (composition_zero h n) :=
      cokernelComparison_map_desc g F h
    haveI : IsIso (cokernelComparison g F ≫ F.map (cokernel.desc g r h)) := by
      rw [hcomp]
      exact hdeg n
    exact IsIso.of_isIso_comp_left (cokernelComparison g F) (F.map (cokernel.desc g r h))
  exact HomologicalComplex.Hom.isIso_of_components (cokernel.desc g r h)

#print axioms desc_isIso

end CodexAIGC.ComplexCokernelComponents
