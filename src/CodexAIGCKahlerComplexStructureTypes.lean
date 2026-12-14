import CodexAIGCKahlerComplexTypeSubspaces
import Mathlib.Order.ModularLattice
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The two complex type generators belong to opposite eigenspaces of
the complexification of the real paired-frame complex structure. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

@[simp] theorem complexStructure_frame_zero (b : PairedFrame n M) (a : Fin n) :
    (frameComplexStructure b).baseChange ℂ (complexFrameBasis b (a,0)) =
      complexFrameBasis b (a,1) := by
  simp [complexFrameBasis, Module.Basis.baseChange_apply,
    LinearMap.baseChange_tmul, frameComplexStructure_zero]

@[simp] theorem complexStructure_frame_one (b : PairedFrame n M) (a : Fin n) :
    (frameComplexStructure b).baseChange ℂ (complexFrameBasis b (a,1)) =
      -complexFrameBasis b (a,0) := by
  simp [complexFrameBasis, Module.Basis.baseChange_apply,
    LinearMap.baseChange_tmul, frameComplexStructure_one,
    TensorProduct.tmul_neg]

theorem complexStructure_holomorphicFrame (b : PairedFrame n M) (a : Fin n) :
    (frameComplexStructure b).baseChange ℂ (holomorphicFrame b a) =
      Complex.I • holomorphicFrame b a := by
  simp only [holomorphicFrame]
  rw [map_sub, map_smul, complexStructure_frame_zero,
    complexStructure_frame_one]
  simp only [smul_sub, smul_smul, Complex.I_mul_I]
  module

theorem complexStructure_antiholomorphicFrame (b : PairedFrame n M) (a : Fin n) :
    (frameComplexStructure b).baseChange ℂ (antiholomorphicFrame b a) =
      -Complex.I • antiholomorphicFrame b a := by
  simp only [antiholomorphicFrame]
  rw [map_add, map_smul, complexStructure_frame_zero,
    complexStructure_frame_one]
  simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg]
  module

theorem frameHolomorphicSubspace_le_eigenspace (b : PairedFrame n M) :
    frameHolomorphicSubspace b ≤ Module.End.eigenspace ((frameComplexStructure b).baseChange ℂ) Complex.I := by
  rw [frameHolomorphicSubspace]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr (complexStructure_holomorphicFrame b a)

theorem frameAntiholomorphicSubspace_le_eigenspace (b : PairedFrame n M) :
    frameAntiholomorphicSubspace b ≤ Module.End.eigenspace ((frameComplexStructure b).baseChange ℂ) (-Complex.I) := by
  rw [frameAntiholomorphicSubspace]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr (complexStructure_antiholomorphicFrame b a)

private theorem complex_I_ne_neg_I : Complex.I ≠ -Complex.I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

theorem frameHolomorphicSubspace_eq_eigenspace (b : PairedFrame n M) :
    frameHolomorphicSubspace b = Module.End.eigenspace ((frameComplexStructure b).baseChange ℂ) Complex.I := by
  apply eq_of_le_of_inf_le_of_le_sup (z := frameAntiholomorphicSubspace b) (frameHolomorphicSubspace_le_eigenspace b)
  · have hd := (Module.End.eigenspaces_iSupIndep ((frameComplexStructure b).baseChange ℂ)).pairwiseDisjoint
      complex_I_ne_neg_I
    have h : Disjoint (Module.End.eigenspace ((frameComplexStructure b).baseChange ℂ) Complex.I)
        (frameAntiholomorphicSubspace b) := hd.mono_right (frameAntiholomorphicSubspace_le_eigenspace b)
    rw [h.eq_bot]
    exact bot_le
  · rw [(frame_type_subspaces_isCompl b).sup_eq_top]
    exact le_top

theorem frameAntiholomorphicSubspace_eq_eigenspace (b : PairedFrame n M) :
    frameAntiholomorphicSubspace b = Module.End.eigenspace ((frameComplexStructure b).baseChange ℂ) (-Complex.I) := by
  apply eq_of_le_of_inf_le_of_le_sup (z := frameHolomorphicSubspace b) (frameAntiholomorphicSubspace_le_eigenspace b)
  · have hd := (Module.End.eigenspaces_iSupIndep ((frameComplexStructure b).baseChange ℂ)).pairwiseDisjoint
      complex_I_ne_neg_I.symm
    have h : Disjoint (Module.End.eigenspace ((frameComplexStructure b).baseChange ℂ) (-Complex.I))
        (frameHolomorphicSubspace b) := hd.mono_right (frameHolomorphicSubspace_le_eigenspace b)
    rw [h.eq_bot]
    exact bot_le
  · rw [(frame_type_subspaces_isCompl b).symm.sup_eq_top]
    exact le_top
end CodexAIGC.MixedHodge.KahlerCovectorOperators