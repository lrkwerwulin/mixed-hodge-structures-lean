import CodexAIGCSl2BlockLefschetz
import CodexAIGCSl2CasimirProjection
import CodexAIGCSl2LiePowerNaturality

/-! The actual L^m is injective on the full ambient weight -m space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_lefschetz_kernel_zero (m : ℕ) (v : V)
    (hv : ⁅b,v⁆=-(m:ℝ) • v) (hL : ((raising ell)^m) v=0) : v=0 := by
  have hpzero : ∀ r : ℕ,positivePrimitiveBlockProjection (V := V) r v=0 := by
    intro r
    let p := positivePrimitiveBlockProjection (V := V) r
    have hweight : ⁅b,p v⁆=-(m:ℝ) • p v := by
      rw [← p.map_lie,hv,map_smul]
    let x : (LieModule.toEnd ℝ RealSl2 (positivePrimitiveBlock (V := V) r) b).eigenspace
        (-(m:ℝ)) := ⟨p v,Module.End.mem_eigenspace_iff.mpr hweight⟩
    obtain ⟨e,he⟩ := book_block_lefschetz_exists (V := V) r m
      (positivePrimitiveBlockIndex (V := V))
    have hx : e x=0 := by
      apply Subtype.ext
      rw [he]
      change ((raising (V := positivePrimitiveBlock (V := V) r) ell)^m) (p v)=0
      rw [← lieMap_raising_pow p,hL,map_zero]
    have hpx := congrArg Subtype.val (e.injective (hx.trans e.map_zero.symm))
    exact hpx
  have hs : (positivePrimitiveBlocksLieEquiv (V := V)).symm v=0 := by
    ext r
    change (positivePrimitiveBlockProjection (V := V) r v : V)=0
    exact congrArg Subtype.val (hpzero r)
  have h := congrArg (positivePrimitiveBlocksLieEquiv (V := V)) hs
  simpa using h

theorem book_lefschetz_weight_injective (m : ℕ) :
    Function.Injective (((raising (V := V) ell)^m).comp
      ((LieModule.toEnd ℝ RealSl2 V b).eigenspace (-(m:ℝ))).subtype) := by
  intro x y hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply book_lefschetz_kernel_zero m ((x:V)-(y:V))
  · have hx := Module.End.mem_eigenspace_iff.mp x.property
    have hy := Module.End.mem_eigenspace_iff.mp y.property
    change ⁅b,(x:V)⁆=-(m:ℝ) • (x:V) at hx
    change ⁅b,(y:V)⁆=-(m:ℝ) • (y:V) at hy
    rw [lie_sub,hx,hy,smul_sub]
  · rw [map_sub]
    exact sub_eq_zero.mpr hxy

end CodexAIGC.MixedHodge.Sl2Lefschetz
