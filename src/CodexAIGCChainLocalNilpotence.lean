import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Pure algebraic mechanism: a genuine chain map homotopic to identity,
locally nilpotent on each term, forces acyclicity. This helper does not
construct subdivision or prove geometric support shrinking. -/
noncomputable section
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.ChainLocalNilpotence
variable {R : Type} [Ring R] {C : ChainComplex (ModuleCat.{0} R) ℕ}

def iterate (S : C ⟶ C) : ℕ → (C ⟶ C)
  | 0 => 𝟙 C
  | r+1 => iterate S r ≫ S

def iterateHomotopy (S : C ⟶ C) (h : Homotopy (𝟙 C) S) :
    ∀ r, Homotopy (𝟙 C) (iterate S r)
  | 0 => Homotopy.refl _
  | r+1 => (iterateHomotopy S h r).trans
      (by simpa only [iterate, Category.comp_id] using h.compLeft (iterate S r))

lemma cycle_is_boundary (S : C ⟶ C) (h : Homotopy (𝟙 C) S)
    (hnil : ∀ n (x : C.X n), ∃ r, ((iterate S r).f n) x = 0)
    (n : ℕ) (x : C.X n) (hx : (C.dFrom n) x = 0) :
    ∃ y : C.xPrev n, (C.dTo n) y = x := by
  obtain ⟨r, hr⟩ := hnil n x
  let H := iterateHomotopy S h r
  have heq := ConcreteCategory.congr_hom (H.comm n) x
  refine ⟨(toPrev n H.hom) x, ?_⟩
  have hd : (dNext n H.hom) x = 0 := by
    rw [dNext_eq_dFrom_fromNext, ConcreteCategory.comp_apply]
    rw [hx, map_zero]
  have hp : prevD n H.hom = toPrev n H.hom ≫ C.dTo n :=
    prevD_eq_toPrev_dTo H.hom n
  simpa only [HomologicalComplex.id_f, ModuleCat.id_apply,
    ModuleCat.hom_add, LinearMap.add_apply, hd, zero_add, hp, ConcreteCategory.comp_apply,
    hr, add_zero] using heq.symm

lemma acyclic_of_homotopy_and_local_nilpotence (S : C ⟶ C)
    (h : Homotopy (𝟙 C) S)
    (hnil : ∀ n (x : C.X n), ∃ r, ((iterate S r).f n) x = 0) : C.Acyclic := by
  intro n
  rw [exactAt_iff]
  apply ModuleCat.shortComplex_exact
  change Function.Exact (C.dTo n) (C.dFrom n)
  intro x
  constructor
  · intro hx
    exact cycle_is_boundary S h hnil n x hx
  · rintro ⟨y, rfl⟩
    have hd := ConcreteCategory.congr_hom (C.dTo_comp_dFrom n) y
    simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hd

end CodexAIGC.MixedHodge.ChainLocalNilpotence



