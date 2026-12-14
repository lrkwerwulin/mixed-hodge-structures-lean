import CodexAIGCSl2GeneralLadderIdentity
import CodexAIGCSl2GlobalLefschetzInjectivity
import CodexAIGCSl2WeightShifts

/-! Corrected primitive criterion: on weight -m the vanishing exponent is
m+1 = 1-μ, rather than the printed μ+1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_primitive_iff_raising_power_zero (m : ℕ) (x : V)
    (hx : ⁅b,x⁆=-(m:ℝ) • x) :
    ⁅lambda,x⁆=0 ↔ ((raising (V := V) ell)^(m+1)) x=0 := by
  constructor
  · intro hp
    by_cases hz : x=0
    · rw [hz,map_zero]
    · let P := bookPrimitiveVector hz hp hx
      exact P.raising_above_top_zero bookBasis_triple rfl (by omega)
  · intro hL
    let ρ := LieModule.toEnd ℝ RealSl2 V
    have hef : ⁅ρ lambda,ρ ell⁆=ρ (-b) := by
      simpa only [LieHom.map_lie] using congrArg ρ bookBasis_triple.lie_e_f
    have hf : ⁅ρ (-b),ρ ell⁆=(-2:ℝ) • ρ ell := by
      simpa only [LieHom.map_lie,map_neg,map_smul,neg_smul] using
        congrArg ρ (bookBasis_triple.lie_lie_smul_f (R := ℝ))
    have hH : ρ (-b) x=(m:ℝ) • x := by
      change ⁅-b,x⁆=(m:ℝ) • x
      rw [neg_lie,hx]
      simp only [neg_smul,neg_neg]
    have h := lowering_power_general (ρ (-b)) (ρ lambda) (ρ ell) hef hf m x
    change ((ρ ell)^(m+1)) x=0 at hL
    rw [hL,map_zero,hH,sub_self,map_zero,smul_zero,add_zero] at h
    apply book_lefschetz_kernel_zero (m+2) (ρ lambda x)
    · change (ρ b) ((ρ lambda) x)=-((m+2:ℕ):ℝ) • (ρ lambda x)
      have hB : LieModule.toEnd ℝ RealSl2 V b x=-(m:ℝ) • x := hx
      rw [commutator_apply_eq _ _ (-2) book_lowering_cartan_relation,hB,map_smul]
      push_cast
      module
    · change ((ρ ell)^(m+2)) (ρ lambda x)=0
      have hn : m+2=(m+1)+1 := by omega
      rw [hn,pow_succ',Module.End.mul_apply,h.symm,map_zero]

end CodexAIGC.MixedHodge.Sl2Lefschetz
