import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex
namespace CodexAIGC.CochainConeBounds
variable {A : Type*} [Category A] [Abelian A]

theorem quotient_homology_epi {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ)
    [Epi (homologyMap f n)] :
    Epi ((HomotopyCategory.homologyFunctor A (.up ℤ) n).map
      ((HomotopyCategory.quotient A (.up ℤ)).map f)) := by
  let H := HomotopyCategory.homologyFunctor A (.up ℤ) n
  let q := HomotopyCategory.quotient A (.up ℤ)
  let e := HomotopyCategory.homologyFunctorFactors A (.up ℤ) n
  have h := e.hom.naturality f
  change H.map (q.map f) ≫ e.hom.app L = e.hom.app K ≫ homologyMap f n at h
  haveI : Epi (H.map (q.map f) ≫ e.hom.app L) := by
    rw [h]
    infer_instance
  exact (epi_comp_iff_of_isIso (H.map (q.map f)) (e.hom.app L)).mp inferInstance

theorem quotient_homology_mono {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ)
    [Mono (homologyMap f n)] :
    Mono ((HomotopyCategory.homologyFunctor A (.up ℤ) n).map
      ((HomotopyCategory.quotient A (.up ℤ)).map f)) := by
  let H := HomotopyCategory.homologyFunctor A (.up ℤ) n
  let q := HomotopyCategory.quotient A (.up ℤ)
  let e := HomotopyCategory.homologyFunctorFactors A (.up ℤ) n
  have h := e.hom.naturality f
  change H.map (q.map f) ≫ e.hom.app L = e.hom.app K ≫ homologyMap f n at h
  haveI : Mono (H.map (q.map f) ≫ e.hom.app L) := by
    rw [h]
    infer_instance
  exact mono_of_mono (H.map (q.map f)) (e.hom.app L)

theorem homology_zero {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ)
    [Epi (homologyMap f n)] [Mono (homologyMap f (n+1))] :
    IsZero ((CochainComplex.mappingCone f).homology n) := by
  let F := HomotopyCategory.homologyFunctor A (.up ℤ) 0
  let T := CochainComplex.mappingCone.triangleh f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  haveI : Epi ((F.shift n).map T.mor₁) := quotient_homology_epi f n
  haveI : Mono ((F.shift (n+1)).map T.mor₁) := quotient_homology_mono f (n+1)
  have h₂ := (F.homologySequence_epi_shift_map_mor₁_iff T hT n).mp inferInstance
  have h₃ := (F.homologySequence_mono_shift_map_mor₁_iff T hT n (n+1) rfl).mp inferInstance
  have hz := (F.homologySequence_exact₃ T hT n (n+1) rfl).isZero_X₂ h₂ h₃
  exact hz.of_iso ((HomotopyCategory.homologyFunctorFactors A (.up ℤ) n).app
    (CochainComplex.mappingCone f)).symm

end CodexAIGC.CochainConeBounds
