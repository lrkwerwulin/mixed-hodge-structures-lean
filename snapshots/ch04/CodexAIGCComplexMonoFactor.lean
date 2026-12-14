import Mathlib.Algebra.Homology.HomologicalComplexLimits

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.ComplexMonoFactor

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasFiniteLimits C]
  {ι : Type*} {c : ComplexShape ι} {K L M : HomologicalComplex C c}

/-- Degreewise factorizations through a monomorphism of complexes determine
a unique chain map over the original target. -/
theorem existsUnique (j : L ⟶ M) [Mono j] (r : K ⟶ M)
    (h : ∀ n, ∃ f : K.X n ⟶ L.X n, f ≫ j.f n = r.f n) :
    ∃! f : K ⟶ L, f ≫ j = r := by
  classical
  choose f hf using h
  let u : K ⟶ L :=
    { f := f
      comm' := by
        intro n m _
        apply (cancel_mono (j.f m)).1
        simp only [Category.assoc]
        rw [← j.comm n m, ← Category.assoc (f n), hf n, hf m]
        exact r.comm n m }
  have hu : u ≫ j = r := by
    apply HomologicalComplex.hom_ext
    intro n
    exact hf n
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact (cancel_mono j).1 (hv.trans hu.symm)

#print axioms existsUnique

end CodexAIGC.ComplexMonoFactor

