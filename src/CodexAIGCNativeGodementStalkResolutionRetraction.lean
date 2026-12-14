import CodexAIGCNativeGodementStalkContractionSteps
import Mathlib.Algebra.Homology.Single

/-! Actual: the genuine stalk complex and its natural
chain retraction to the single stalk in degree zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def stalkResolutionComplex (x : X) (A : SheafCategory R X) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  ((godementStalkFunctor R X x).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((resolutionFunctor R X).obj A)

def stalkResolutionRetraction (x : X) (A : SheafCategory R X) :
    stalkResolutionComplex R X x A ⟶
      (CochainComplex.single₀ (ModuleCat.{u} R)).obj
        ((godementStalkFunctor R X x).obj A) :=
  (CochainComplex.toSingle₀Equiv _ _).symm (stalkDegreeRetraction R X x A 0)

@[simp] lemma stalkResolutionRetraction_f_zero (x : X) (A : SheafCategory R X) :
    (stalkResolutionRetraction R X x A).f 0 = stalkDegreeRetraction R X x A 0 := by
  exact CochainComplex.toSingle₀Equiv_symm_apply_f_zero _

@[simp] lemma stalkResolutionRetraction_f_succ (x : X) (A : SheafCategory R X) (n : ℕ) :
    (stalkResolutionRetraction R X x A).f (n+1) = 0 := by
  exact CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _

lemma stalkResolutionRetraction_naturality (x : X) {A B : SheafCategory R X}
    (f : A ⟶ B) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((resolutionFunctor R X).map f) ≫ stalkResolutionRetraction R X x B =
      stalkResolutionRetraction R X x A ≫
        (CochainComplex.single₀ (ModuleCat.{u} R)).map
          ((godementStalkFunctor R X x).map f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    simp only [HomologicalComplex.comp_f, stalkResolutionRetraction_f_zero,
      CochainComplex.single₀_map_f_zero]
    change (godementStalkFunctor R X x).map ((degreeFunctor R X 0).map f) ≫
      stalkDegreeRetraction R X x B 0 = stalkDegreeRetraction R X x A 0 ≫
        (godementStalkFunctor R X x).map f
    simpa only [quotientIterFunctor, Functor.id_map] using
      stalkDegreeRetraction_naturality R X x f 0
  | succ n =>
    simp only [HomologicalComplex.comp_f, stalkResolutionRetraction_f_succ,
      comp_zero, zero_comp]

end CodexAIGC.MixedHodge.NativeGodement


