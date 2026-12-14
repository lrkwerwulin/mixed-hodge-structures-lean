import CodexAIGCLocalClosedZeroSheafKernel

/-! The actual locally constant real sheaf is the native categorical kernel
of the genuine degree-zero exterior differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedZeroLocallyConstantSheafIso :
    closedZeroSheaf (E := E) ≅ locallyConstantRealSheaf (E := E) where
  hom := ObjectProperty.homMk (closedZeroLocallyConstantPresheafIso (E := E)).hom
  inv := ObjectProperty.homMk (closedZeroLocallyConstantPresheafIso (E := E)).inv
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    exact (closedZeroLocallyConstantPresheafIso (E := E)).hom_inv_id
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    exact (closedZeroLocallyConstantPresheafIso (E := E)).inv_hom_id

def locallyConstantSheafInclusion :
    locallyConstantRealSheaf (E := E) ⟶ differentialFormSheaf (E := E) 0 :=
  (closedZeroLocallyConstantSheafIso (E := E)).inv ≫ closedZeroSheafInclusion

theorem locallyConstantSheafInclusion_differential :
    locallyConstantSheafInclusion (E := E) ≫ formSheafDifferential (E := E) 0 = 0 := by
  simp only [locallyConstantSheafInclusion, Category.assoc,
    closedZeroSheafInclusion_differential, comp_zero]

def locallyConstantSheafKernelIsLimit :
    IsLimit (KernelFork.ofι (locallyConstantSheafInclusion (E := E))
      locallyConstantSheafInclusion_differential) :=
  KernelFork.IsLimit.ofι _ _
    (fun f hf => closedZeroSheafKernelLift f hf ≫
      (closedZeroLocallyConstantSheafIso (E := E)).hom)
    (by
      intro S f hf
      simp only [locallyConstantSheafInclusion, Category.assoc, Iso.hom_inv_id_assoc,
        closedZeroSheafKernelLift_fac])
    (by
      intro S f hf m hm
      apply (cancel_mono (closedZeroLocallyConstantSheafIso (E := E)).inv).mp
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply Fork.IsLimit.hom_ext (closedZeroSheafKernelIsLimit (E := E))
      change (m ≫ (closedZeroLocallyConstantSheafIso (E := E)).inv) ≫
          closedZeroSheafInclusion = closedZeroSheafKernelLift f hf ≫ closedZeroSheafInclusion
      rw [Category.assoc, closedZeroSheafKernelLift_fac]
      exact hm)

end CodexAIGC.MixedHodge.LocalDifferentialForms
