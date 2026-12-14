import Mathlib.Algebra.Homology.ModelCategory.Injective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped CochainComplex.Plus.modelCategoryQuillen
namespace CodexAIGC.StrictInjectiveLift
variable {A : Type*} [Category* A] [Abelian A]

theorem exists_lift {C D J : CochainComplex.Plus A} (a : C ⟶ D)
    [Mono a] [QuasiIso a.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] (u : C ⟶ J) :
    ∃ g : D ⟶ J, a ≫ g = u := by
  letI : WeakEquivalence a :=
    (CochainComplex.Plus.modelCategoryQuillen.weakEquivalence_iff a).mpr inferInstance
  letI : IsFibrant J :=
    (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff J).mpr (fun _ => inferInstance)
  let sq : CommSq u a (terminal.from J) (terminal.from D) := ⟨by simp⟩
  exact ⟨sq.lift,sq.fac_left⟩

end CodexAIGC.StrictInjectiveLift
