import CodexAIGCStacksFinitePresentationIdealSheaf

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleDominating.lean
SHA-256 d3c0e1c3c0b04e978db56edcae97d1467bc27900b18d9998eab6b6e52755da80
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace CodexAIGC.Stacks.Blowup

/-- A product of finitely many finite-type quasi-coherent ideal sheaves is of finite type. -/
theorem isFiniteType_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (hI : ∀ i, (I i).IsFiniteType) :
    (s.prod I).IsFiniteType := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V
    simpa using Ideal.fg_top Γ(X, V.1)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hI a).mul ih

/-- The support of a product of finitely many quasi-coherent ideal sheaves, each supported away
from an open `U`, is again disjoint from `U`: the support of a product is the union of the
supports. -/
theorem disjoint_support_prod {X : Scheme.{u}} (U : X.Opens) {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData)
    (hI : ∀ i ∈ s, Disjoint (U : Set X) ((I i).support : Set X)) :
    Disjoint (U : Set X) ((∏ i ∈ s, I i).support : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    refine Set.disjoint_left.mpr fun x hxU hx ↦ ?_
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul,
      TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact (Set.disjoint_left.mp (hI a (Finset.mem_insert_self ..))) hxU hx
    · exact (Set.disjoint_left.mp (ih fun j hj ↦ hI j (Finset.mem_insert_of_mem hj))) hxU hx

/-- The product of finitely presented centres supported outside `U` is again
a finitely presented centre supported outside `U`. -/
theorem finitePresentation_disjoint_prod {X : Scheme.{u}} (U : X.Opens) {ι : Type*}
    (s : Finset ι) (I : ι → X.IdealSheafData)
    (hfp : ∀ i ∈ s, FinitePresentation (I i).subschemeι)
    (hdisj : ∀ i ∈ s, Disjoint (U : Set X) ((I i).support : Set X)) :
    FinitePresentation (s.prod I).subschemeι ∧
      Disjoint (U : Set X) ((s.prod I).support : Set X) := by
  refine ⟨(finitePresentation_subschemeι_iff_isFiniteType _).mpr ?_,
    disjoint_support_prod U s I hdisj⟩
  classical
  clear hdisj
  induction s using Finset.induction_on with
  | empty =>
      intro V
      simpa using Ideal.fg_top Γ(X, V.1)
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact ((finitePresentation_subschemeι_iff_isFiniteType _).mp
        (hfp a (Finset.mem_insert_self ..))).mul (ih
          (fun j hj => hfp j (Finset.mem_insert_of_mem hj)))

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.isFiniteType_prod
#print axioms CodexAIGC.Stacks.Blowup.disjoint_support_prod
#print axioms CodexAIGC.Stacks.Blowup.finitePresentation_disjoint_prod
