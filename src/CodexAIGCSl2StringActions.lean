import CodexAIGCSl2StringKernel

/-! The book operators on the genuine basis of a primitive string. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
namespace PrimitiveWeightVector
variable {w : V} {μ : ℝ} (P : PrimitiveWeightVector (-b) lambda w μ)
  (m : ℕ) (hm : μ=-(m:ℝ))

def bookStringBasis : Module.Basis (Fin (m+1)) ℝ (P.bookStringSubmodule m hm) :=
  P.stringBasis bookBasis_triple m hm

@[simp] theorem bookStringBasis_coe (i : Fin (m+1)) :
    (P.bookStringBasis m hm i : V)=((raising ell)^i.val) w :=
  P.stringBasis_apply_coe bookBasis_triple m hm i

theorem bookString_lowering_zero :
    ⁅lambda,P.bookStringBasis m hm 0⁆=0 := by
  apply Subtype.ext
  change lowering lambda (P.bookStringBasis m hm 0 : V)=0
  simpa only [bookStringBasis_coe,Fin.val_zero,pow_zero,Module.End.one_apply] using P.primitive

theorem bookString_lowering_succ (i : Fin m) :
    ⁅lambda,P.bookStringBasis m hm ⟨i.val+1,by omega⟩⁆=
      (((i.val+1:ℕ):ℝ)*((m-i.val:ℕ):ℝ)) •
        P.bookStringBasis m hm ⟨i.val,by omega⟩ := by
  apply Subtype.ext
  change lowering lambda (P.bookStringBasis m hm ⟨i.val+1,by omega⟩ : V)=
    (((i.val+1:ℕ):ℝ)*((m-i.val:ℕ):ℝ)) •
      (P.bookStringBasis m hm ⟨i.val,by omega⟩ : V)
  simp only [bookStringBasis_coe]
  rw [P.lowering_raising_succ bookBasis_triple,hm]
  rw [Nat.cast_sub (by omega)]
  simp

theorem bookString_raising_succ (i : Fin m) :
    ⁅ell,P.bookStringBasis m hm ⟨i.val,by omega⟩⁆=
      P.bookStringBasis m hm ⟨i.val+1,by omega⟩ := by
  apply Subtype.ext
  change raising ell (P.bookStringBasis m hm ⟨i.val,by omega⟩ : V)=
    (P.bookStringBasis m hm ⟨i.val+1,by omega⟩ : V)
  simp only [bookStringBasis_coe,pow_succ',Module.End.mul_apply]

theorem bookString_raising_top :
    ⁅ell,P.bookStringBasis m hm ⟨m,by omega⟩⁆=0 := by
  apply Subtype.ext
  change raising ell (P.bookStringBasis m hm ⟨m,by omega⟩ : V)=0
  simp only [bookStringBasis_coe,← Module.End.mul_apply,← pow_succ']
  exact P.raising_top_succ_zero bookBasis_triple hm

theorem bookString_cartan (i : Fin (m+1)) :
    ⁅b,P.bookStringBasis m hm i⁆=
      (-(m:ℝ)+2*(i.val:ℝ)) • P.bookStringBasis m hm i := by
  apply Subtype.ext
  change ⁅b,(P.bookStringBasis m hm i : V)⁆=
    (-(m:ℝ)+2*(i.val:ℝ)) • (P.bookStringBasis m hm i : V)
  simp only [bookStringBasis_coe,← grading_neg_b_apply]
  simpa only [hm] using P.raising_weight bookBasis_triple i.val

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz

