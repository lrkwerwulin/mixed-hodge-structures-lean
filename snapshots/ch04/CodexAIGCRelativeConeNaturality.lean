import CodexAIGCRelativeConeTriangle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CochainComplex
namespace CodexAIGC.RelativeConeNaturality
variable {A : Type*} [Category A] [Abelian A]

theorem projection_naturality {K₁ L₁ K₂ L₂ : CochainComplex A ℤ}
    {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}
    (H : Homotopy (f₁ ≫ b) (a ≫ f₂)) :
    (CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-1)).map (mappingCone.mapOfHomotopy H) ≫
      RelativeConeProjection.projection f₂ = RelativeConeProjection.projection f₁ ≫ a := by
  rw [RelativeConeTriangle.projection_eq,RelativeConeTriangle.projection_eq]
  dsimp only [Triangle.invRotate,Triangle.mk_mor₁]
  simp only [Category.assoc,Preadditive.comp_neg,Preadditive.neg_comp]
  apply congrArg Neg.neg
  let B := CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-1)
  let u := (shiftEquiv (CochainComplex A ℤ) (1 : ℤ)).unitIso.inv
  have hc := congrArg B.map (mappingCone.triangleMapOfHomotopy_comm₃ H)
  simp only [CategoryTheory.Functor.map_comp] at hc
  have hu : B.map (a⟦(1 : ℤ)⟧') ≫ u.app K₂ = u.app K₁ ≫ a := by
    have h := u.naturality a
    change B.map (a⟦(1 : ℤ)⟧') ≫ u.app K₂ = u.app K₁ ≫ a at h
    exact h
  calc
   _ = (B.map (mappingCone.mapOfHomotopy H) ≫ B.map (mappingCone.triangle f₂).mor₃) ≫ u.app K₂ :=
     (Category.assoc _ _ _).symm
   _ = (B.map (mappingCone.triangle f₁).mor₃ ≫ B.map (a⟦(1 : ℤ)⟧')) ≫ u.app K₂ :=
     congrArg (fun m => m ≫ u.app K₂) hc
   _ = B.map (mappingCone.triangle f₁).mor₃ ≫ (B.map (a⟦(1 : ℤ)⟧') ≫ u.app K₂) := Category.assoc _ _ _
   _ = B.map (mappingCone.triangle f₁).mor₃ ≫ (u.app K₁ ≫ a) :=
     congrArg (fun m => B.map (mappingCone.triangle f₁).mor₃ ≫ m) hu
   _ = _ := rfl

end CodexAIGC.RelativeConeNaturality
