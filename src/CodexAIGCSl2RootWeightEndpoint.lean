import CodexAIGCSl2RootEndpoint
import CodexAIGCSl2LowestCasimir

/-! The opposite primitive endpoint bounds weights of an actual Casimir block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem rootPower_weight (B F : Module.End ℝ V) (c : ℝ)
    (hc : ⁅B,F⁆=c • F) {v : V} {μ : ℝ} (hv : B v=μ • v) (n : ℕ) :
    B ((F^n) v)=(μ+(n:ℝ)*c) • ((F^n) v) := by
  rw [commutator_apply_eq B (F^n) ((n:ℝ)*c) (commutator_power B F c hc n),hv,map_smul]
  module

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_casimir_block_weight_upper_bound (m : ℕ) (n : ℕ∞)
    {v : bookCasimirBlock (V := V) (casimirEigenvalue m) n} {μ : ℝ}
    (hv : v≠0) (hμ : LieModule.toEnd ℝ RealSl2 _ b v=μ • v) : μ≤(m:ℝ) := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue m) n
  let ρ := LieModule.toEnd ℝ RealSl2 A
  have hf : ⁅ρ b,ρ ell⁆=(2:ℝ) • ρ ell := by
    have h := congrArg ρ (bookBasis_triple.lie_lie_smul_f (R := ℝ))
    simp only [LieHom.map_lie,map_neg,neg_lie,map_smul] at h
    simpa only [neg_neg,neg_smul] using congrArg Neg.neg h
  obtain ⟨k,hk,hk0⟩ := nilpotent_root_endpoint (ρ ell) book_raising_isNilpotent hv
  let w : A := ((ρ ell)^k) v
  have hw : ρ b w=(μ+2*(k:ℝ)) • w := by
    have hh := rootPower_weight (ρ b) (ρ ell) 2 hf hμ k
    simpa only [mul_comm] using hh
  have hprim : ρ ell w=0 := by
    simpa only [w,← Module.End.mul_apply,← pow_succ'] using hk0
  let P : PrimitiveWeightVector b ell w (-(μ+2*(k:ℝ))) := {
    ne_zero := hk
    primitive := hprim
    weight := by
      change -(ρ b w)=-(μ+2*(k:ℝ)) • w
      rw [hw,neg_smul] }
  have hh := book_casimir_block_lowest_primitive_weight m n P
  have heq : μ+2*(k:ℝ)=(m:ℝ) := neg_inj.mp hh
  have hkp : (0:ℝ)≤(k:ℝ) := Nat.cast_nonneg k
  linarith

end CodexAIGC.MixedHodge.Sl2Lefschetz
