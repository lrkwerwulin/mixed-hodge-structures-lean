import CodexAIGCSl2IntegralSpectrum
import CodexAIGCSl2PrimitiveOperators

/-! Full eigenspace root shifts and the real-indexed internal decomposition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

theorem book_raising_cartan_relation :
    ⁅LieModule.toEnd ℝ RealSl2 V b,LieModule.toEnd ℝ RealSl2 V ell⁆=
      (2:ℝ) • LieModule.toEnd ℝ RealSl2 V ell := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  have h := congrArg ρ (bookBasis_triple.lie_lie_smul_f (R := ℝ))
  simp only [LieHom.map_lie,map_neg,neg_lie,map_smul] at h
  simpa only [neg_neg,neg_smul] using congrArg Neg.neg h

theorem book_lowering_cartan_relation :
    ⁅LieModule.toEnd ℝ RealSl2 V b,LieModule.toEnd ℝ RealSl2 V lambda⁆=
      (-2:ℝ) • LieModule.toEnd ℝ RealSl2 V lambda := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  have h := congrArg ρ (bookBasis_triple.lie_h_e_smul (R := ℝ))
  simp only [LieHom.map_lie,map_neg,neg_lie,map_smul] at h
  calc
    ⁅ρ b,ρ lambda⁆ = -((2:ℝ) • ρ lambda) := by
      simpa only [neg_neg] using congrArg Neg.neg h
    _ = (-2:ℝ) • ρ lambda := by module

theorem book_raising_map_weight (μ : ℝ) :
    ((LieModule.toEnd ℝ RealSl2 V b).eigenspace μ).map
      (LieModule.toEnd ℝ RealSl2 V ell) ≤
        (LieModule.toEnd ℝ RealSl2 V b).eigenspace (μ+2) := by
  apply Submodule.map_le_iff_le_comap.mpr
  intro v hv
  apply Module.End.mem_eigenspace_iff.mpr
  rw [commutator_apply_eq _ _ 2 book_raising_cartan_relation,
    Module.End.mem_eigenspace_iff.mp hv,map_smul]
  module

theorem book_lowering_map_weight (μ : ℝ) :
    ((LieModule.toEnd ℝ RealSl2 V b).eigenspace μ).map
      (LieModule.toEnd ℝ RealSl2 V lambda) ≤
        (LieModule.toEnd ℝ RealSl2 V b).eigenspace (μ-2) := by
  apply Submodule.map_le_iff_le_comap.mpr
  intro v hv
  apply Module.End.mem_eigenspace_iff.mpr
  rw [commutator_apply_eq _ _ (-2) book_lowering_cartan_relation,
    Module.End.mem_eigenspace_iff.mp hv,map_smul]
  module

theorem book_real_weight_decomposition [FiniteDimensional ℝ V] :
    DirectSum.IsInternal (fun μ : ℝ =>
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieModule.toEnd ℝ RealSl2 V b).eigenspaces_iSupIndep book_real_weight_spaces_span

end CodexAIGC.MixedHodge.Sl2Lefschetz
