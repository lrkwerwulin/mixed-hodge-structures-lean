import CodexAIGCSl2StringKernel
import CodexAIGCSl2BookCasimirPrimitive
import CodexAIGCSl2PrimitiveExistence

/-! Actual primitive string representations are irreducible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
namespace PrimitiveWeightVector

theorem bookString_irreducible {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) (m : ℕ) (hm : μ=-(m:ℝ))
    (U : LieSubmodule ℝ RealSl2 (P.bookStringSubmodule m hm)) :
    U=⊥ ∨ U=⊤ := by
  by_cases hu : U=⊥
  · exact Or.inl hu
  right
  letI : Nontrivial U := (LieSubmodule.nontrivial_iff_ne_bot (N := U)).mpr hu
  obtain ⟨r,z,Q⟩ := book_exists_primitive_integer_weight (V := U)
  let basis := P.stringBasis bookBasis_triple m hm
  have hz : (z : P.bookStringSubmodule m hm)∈Submodule.span ℝ {basis 0} := by
    rw [← P.bookString_lowering_kernel m hm]
    exact Q.ambient.primitive
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hz
  have hane : a≠0 := by
    intro h
    apply Q.ambient.ne_zero
    simpa [h] using ha.symm
  have hb0 : basis 0∈U := by
    have hs := U.smul_mem a⁻¹ z.property
    rw [← ha] at hs
    simpa [smul_smul,hane] using hs
  have hpow : ∀ j : ℕ,((raising (V := P.bookStringSubmodule m hm) ell)^j) (basis 0)∈U := by
    intro j
    induction j with
    | zero => simpa using hb0
    | succ j ih =>
      simp only [pow_succ',Module.End.mul_apply]
      change ⁅ell,((raising (V := P.bookStringSubmodule m hm) ell)^j) (basis 0)⁆∈U
      exact U.lie_mem ih
  have hb : ∀ i : Fin (m+1),basis i∈U := by
    intro i
    have heq : ((raising (V := P.bookStringSubmodule m hm) ell)^i.val) (basis 0)=basis i := by
      apply Subtype.ext
      have hcoe : ∀ j : ℕ,
          (((raising (V := P.bookStringSubmodule m hm) ell)^j) (basis 0) : V)=
            ((raising ell)^j) w := by
        intro j
        induction j with
        | zero => simp [basis,stringBasis_apply_coe]
        | succ j ih =>
          simp only [pow_succ',Module.End.mul_apply]
          change raising ell (((raising (V := P.bookStringSubmodule m hm) ell)^j)
            (basis 0) : V)=raising ell (((raising ell)^j) w)
          exact congrArg (raising ell) ih
      simpa [basis,stringBasis_apply_coe] using hcoe i.val
    rw [← heq]
    exact hpow i.val
  apply le_antisymm le_top
  change ⊤≤U.toSubmodule
  rw [← basis.span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hb i)

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz
