import CodexAIGCSl2StringSubmodule
import CodexAIGCSl2LoweringBasisKernel

/-! The lowering kernel of an actual primitive string is its primitive line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
namespace PrimitiveWeightVector

theorem bookString_lowering_kernel {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) (m : ℕ) (hm : μ=-(m:ℝ)) :
    primitiveSpace (V := P.bookStringSubmodule m hm) lambda =
      Submodule.span ℝ {P.stringBasis bookBasis_triple m hm 0} := by
  apply lowering_basis_kernel m (P.stringBasis bookBasis_triple m hm)
    (lowering (V := P.bookStringSubmodule m hm) lambda)
    (fun i => ((i.val+1 : ℕ):ℝ)*((m-i.val : ℕ):ℝ))
  · intro i
    have hi : 0<m-i.val := by omega
    exact mul_ne_zero (by positivity) (by exact_mod_cast (Nat.ne_of_gt hi))
  · apply Subtype.ext
    change lowering lambda (P.stringBasis bookBasis_triple m hm 0 : V)=0
    simpa only [stringBasis_apply_coe,Fin.val_zero,pow_zero,Module.End.one_apply] using P.primitive
  · intro i
    apply Subtype.ext
    change lowering lambda ((P.stringBasis bookBasis_triple m hm
      ⟨i.val+1,by omega⟩ : V)) =
        (((i.val+1 : ℕ):ℝ)*((m-i.val : ℕ):ℝ)) •
          (P.stringBasis bookBasis_triple m hm ⟨i.val,by omega⟩ : V)
    simp only [stringBasis_apply_coe]
    rw [P.lowering_raising_succ bookBasis_triple,hm]
    have hi : ((m-i.val : ℕ):ℝ)=(m:ℝ)-(i.val:ℝ) := by
      rw [Nat.cast_sub (by omega)]
    simp only [Nat.cast_add,Nat.cast_one,hi,neg_neg]

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz
