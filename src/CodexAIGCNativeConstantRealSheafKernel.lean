import CodexAIGCNativeConstantRealSheafIso

/-! The genuine native constant coefficient sheaf is the actual kernel of
exterior differentiation in degree zero, by the proved sheaf dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeConstantRealSheafKernelIsLimit :
    IsLimit (KernelFork.ofι (nativeConstantRealSheafInclusion (E := E))
      nativeConstantRealSheafInclusion_differential) :=
  KernelFork.IsLimit.ofι _ _
    (fun f hf => closedZeroSheafKernelLift f hf ≫
      (closedZeroLocallyConstantSheafIso (E := E)).hom ≫
      (nativeConstantRealSheafIso (E := E)).inv)
    (by
      intro S f hf
      simp only [nativeConstantRealSheafInclusion, locallyConstantSheafInclusion,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        closedZeroSheafKernelLift_fac (E := E)])
    (by
      intro S f hf m hm
      apply (cancel_mono (nativeConstantRealSheafIso (E := E)).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id]
      apply (cancel_mono (closedZeroLocallyConstantSheafIso (E := E)).inv).mp
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply Fork.IsLimit.hom_ext (closedZeroSheafKernelIsLimit (E := E))
      change (m ≫ (nativeConstantRealSheafIso (E := E)).hom ≫
        (closedZeroLocallyConstantSheafIso (E := E)).inv) ≫
          closedZeroSheafInclusion =
        closedZeroSheafKernelLift f hf ≫ closedZeroSheafInclusion
      rw [closedZeroSheafKernelLift_fac (E := E)]
      simpa only [nativeConstantRealSheafInclusion, locallyConstantSheafInclusion,
        Category.assoc] using hm)

end CodexAIGC.MixedHodge.LocalDifferentialForms
