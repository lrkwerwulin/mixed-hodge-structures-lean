import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Abelian.ShortExact

/-! Actual exact sequences, cohomology objects and augmented resolutions.
Resolution is defined independently of injectivity, as in 4.25. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.Voisin.Ch04
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

abbrev ExactSequence (S : ShortComplex C) : Prop := S.Exact
abbrev ShortExactSequence (S : ShortComplex C) : Prop := S.ShortExact
abbrev InjectiveObject (I : C) : Prop := Injective I

theorem injectiveObject_iff_extension (I : C) : InjectiveObject I ↔
    ∀ {A B : C} (f : A ⟶ B) [Mono f] (g : A ⟶ I),
      ∃ h : B ⟶ I, f ≫ h = g := by
  constructor
  · intro h A B f hf g
    exact h.factors g f
  · intro h
    exact ⟨fun g f hf => h f g⟩

abbrev Cohomology (K : CochainComplex C ℤ) (i : ℤ) := K.homology i

/-- An augmented nonnegative cochain complex exact at every term,
including its augmentation. No injectivity is required. -/
structure Resolution (A : C) where
  complex : CochainComplex C ℕ
  ι : A ⟶ complex.X 0
  zero : ι ≫ complex.d 0 1 = 0
  mono : Mono ι
  exact₀ : (ShortComplex.mk ι (complex.d 0 1) zero).Exact
  exact_succ : ∀ i, complex.ExactAt (i+1)

attribute [instance] Resolution.mono

def injectiveResolutionUnderlying {A : C} (I : InjectiveResolution A) : Resolution A where
  complex := I.cocomplex
  ι := I.ι.f 0
  zero := I.ι_f_zero_comp_complex_d
  mono := inferInstance
  exact₀ := I.exact₀
  exact_succ := I.cocomplex_exactAt_succ

theorem lemma_4_26 [EnoughInjectives C] (A : C) :
    ∃ R : Resolution A, ∀ n, Injective (R.complex.X n) := by
  let I := injectiveResolution A
  exact ⟨injectiveResolutionUnderlying I,fun n => I.injective n⟩

abbrev DerivedAcyclic {D : Type*} [Category* D] [Abelian D]
    [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive] (A : C) : Prop :=
  ∀ n : ℕ, IsZero ((F.rightDerived (n+1)).obj A)

end CodexAIGC.Voisin.Ch04
