import CodexAIGCSl2CasimirProjection
import CodexAIGCSl2DirectSumEigenspaces
import CodexAIGCSl2LieWeightEquivalences

/-! The actual full weight space decomposes into its Casimir-block weight spaces. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def blockWeightDecompositionEquiv (μ : ℝ) :
    (⨁ (r : ℕ),(LieModule.toEnd ℝ RealSl2 (positivePrimitiveBlock (V := V) r) b).eigenspace μ) ≃ₗ[ℝ]
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ := by
  let D := ⨁ (r : ℕ),positivePrimitiveBlock (V := V) r
  let B := fun r => LieModule.toEnd ℝ RealSl2 (positivePrimitiveBlock (V := V) r) b
  have hB : DirectSum.lmap B=LieModule.toEnd ℝ RealSl2 D b := by
    ext x r
    rfl
  exact (directSumEigenspaceEquiv B μ).trans
    ((LinearEquiv.ofEq _ _ (congrArg (fun F : Module.End ℝ D => F.eigenspace μ) hB)).trans
      (lieEquivWeightEquiv (positivePrimitiveBlocksLieEquiv (V := V)) b μ))

theorem blockWeightDecompositionEquiv_component (μ : ℝ)
    (x : ⨁ (r : ℕ),(LieModule.toEnd ℝ RealSl2 (positivePrimitiveBlock (V := V) r) b).eigenspace μ)
    (r : ℕ) :
    positivePrimitiveBlockProjection (V := V) r (blockWeightDecompositionEquiv μ x : V)=
      (x r : positivePrimitiveBlock (V := V) r) := by
  change (((positivePrimitiveBlocksLieEquiv (V := V)).symm
    ((positivePrimitiveBlocksLieEquiv (V := V))
      (directSumEigenspaceEquiv (fun r => LieModule.toEnd ℝ RealSl2
        (positivePrimitiveBlock (V := V) r) b) μ x : ⨁ (r : ℕ),positivePrimitiveBlock (V := V) r))) r)=_
  rw [LieModuleEquiv.symm_apply_apply]
  exact directSumEigenspaceEquiv_apply _ _ _ _

theorem blockWeightDecompositionEquiv_symm_component (μ : ℝ)
    (v : (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ) (r : ℕ) :
    (((blockWeightDecompositionEquiv (V := V) μ).symm v) r : positivePrimitiveBlock (V := V) r)=
      positivePrimitiveBlockProjection (V := V) r v := by
  have h := blockWeightDecompositionEquiv_component μ
    ((blockWeightDecompositionEquiv (V := V) μ).symm v) r
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem positivePrimitiveBlockProjection_ext {v w : V}
    (h : ∀ r,positivePrimitiveBlockProjection (V := V) r v=
      positivePrimitiveBlockProjection (V := V) r w) : v=w := by
  apply (positivePrimitiveBlocksLieEquiv (V := V)).symm.injective
  ext r
  exact congrArg Subtype.val (h r)

end CodexAIGC.MixedHodge.Sl2Lefschetz
