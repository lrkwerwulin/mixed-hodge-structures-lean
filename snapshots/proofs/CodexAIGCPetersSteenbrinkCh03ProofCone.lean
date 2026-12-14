import CodexAIGCPetersSteenbrinkCh03Complete

/-! The cone comparison and quasi-isomorphism steps in 3.22(1).
The cone map is fixed by its three matrix blocks, including the homotopy. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Cone
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04
variable {C : Type*} [Category C] [Abelian C]
  {A B A' B' : CochainComplex C ℤ} {f : A ⟶ B} {g : A' ⟶ B'}
  (a : A ⟶ A') (b : B ⟶ B')

theorem p3_22_cone_quasiIso (h : Homotopy (f ≫ b) (a ≫ g))
    [QuasiIso a] [QuasiIso b] :
    QuasiIso (coneComparisonFromHomotopy a b h) := by sorry

theorem p3_22_cone_inclusion_square (h : Homotopy (f ≫ b) (a ≫ g)) :
    CochainComplex.mappingCone.inr f ≫ coneComparisonFromHomotopy a b h =
      b ≫ CochainComplex.mappingCone.inr g := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Cone
