import CodexAIGCRelativeConeTriangle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex CochainComplex
namespace CodexAIGC.RelativeConeExactness
variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]
    (F : A ⥤ B) [F.Additive]

def triangle {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    Triangle (HomotopyCategory B (.up ℤ)) :=
  (HomotopyCategory.quotient B (.up ℤ)).mapTriangle.obj
    ((F.mapHomologicalComplex (.up ℤ)).mapTriangle.obj (mappingCone.triangle f).invRotate)

theorem distinguished {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    triangle F f ∈ distTriang (HomotopyCategory B (.up ℤ)) := by
  let G := F.mapHomologicalComplex (.up ℤ)
  let q := HomotopyCategory.quotient B (.up ℤ)
  let e := ((G.mapTriangleInvRotateIso).app (mappingCone.triangle f)).symm ≪≫
    (CategoryTheory.Pretriangulated.invRotate (CochainComplex B ℤ)).mapIso (mappingCone.mapTriangleIso f F)
  let e' := q.mapTriangle.mapIso e ≪≫
    ((q.mapTriangleInvRotateIso).app (mappingCone.triangle (G.map f))).symm
  exact isomorphic_distinguished _
    (inv_rot_of_distTriang _ (HomotopyCategory.mappingCone_triangleh_distinguished (G.map f))) _ e'

theorem exact {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ) :
    ∃ h : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (RelativeConeProjection.projection f)) n ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) n = 0,
      (ShortComplex.mk _ _ h).Exact := by
  rw [RelativeConeTriangle.projection_eq]
  let G := F.mapHomologicalComplex (.up ℤ)
  let T := triangle F f
  have hT := distinguished F f
  let H := HomotopyCategory.homologyFunctor B (.up ℤ) n
  let S := (shortComplexOfDistTriangle T hT).map H
  have hS : S.Exact := H.map_distinguished_exact T hT
  let p := (mappingCone.triangle f).invRotate.mor₁
  let u := homologyMap (G.map p) n
  let v := homologyMap (G.map f) n
  let e₁ := (HomotopyCategory.homologyFunctorFactors B (.up ℤ) n).app (G.obj ((mappingCone f)⟦(-1 : ℤ)⟧))
  let e₂ := (HomotopyCategory.homologyFunctorFactors B (.up ℤ) n).app (G.obj K)
  let e₃ := (HomotopyCategory.homologyFunctorFactors B (.up ℤ) n).app (G.obj L)
  have h₁ : S.f ≫ e₂.hom = e₁.hom ≫ u :=
    (HomotopyCategory.homologyFunctorFactors B (.up ℤ) n).hom.naturality (G.map p)
  have h₂ : S.g ≫ e₃.hom = e₂.hom ≫ v :=
    (HomotopyCategory.homologyFunctorFactors B (.up ℤ) n).hom.naturality (G.map f)
  have hz : u ≫ v = 0 := by
    apply (cancel_epi e₁.hom).mp
    calc
     _ = (S.f ≫ e₂.hom) ≫ v := by exact (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ v) h₁.symm)
     _ = S.f ≫ (S.g ≫ e₃.hom) := by
       exact (Category.assoc _ _ _).trans (congrArg (fun m => S.f ≫ m) h₂.symm)
     _ = 0 := by rw [← Category.assoc,S.zero,zero_comp]
     _ = _ := (comp_zero).symm
  let E : S ≅ ShortComplex.mk u v hz := ShortComplex.isoMk e₁ e₂ e₃ h₁.symm h₂.symm
  exact ⟨hz,(ShortComplex.exact_iff_of_iso E).mp hS⟩

end CodexAIGC.RelativeConeExactness
