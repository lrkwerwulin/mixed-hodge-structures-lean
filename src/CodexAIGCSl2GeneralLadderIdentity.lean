import CodexAIGCSl2PrimitiveOperators

/-! The actual ladder identity for arbitrary vectors, without primitivity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem lowering_power_general (H E F : Module.End ℝ V)
    (hef : ⁅E,F⁆=H) (hf : ⁅H,F⁆=(-2:ℝ) • F) (n : ℕ) (v : V) :
    E ((F^(n+1)) v)=(F^(n+1)) (E v)+
      ((n+1:ℕ):ℝ) • ((F^n) (H v-(n:ℝ) • v)) := by
  induction n with
  | zero =>
      have hh := LinearMap.congr_fun hef v
      simp only [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply] at hh
      simp only [zero_add,pow_one,pow_zero,Module.End.one_apply,Nat.cast_one,
        Nat.cast_zero,zero_smul,sub_zero,one_smul]
      simpa only [add_comm] using sub_eq_iff_eq_add.mp hh
  | succ n ih =>
      have hc : E (F ((F^(n+1)) v))=
          F (E ((F^(n+1)) v))+H ((F^(n+1)) v) := by
        have hh := LinearMap.congr_fun hef ((F^(n+1)) v)
        simp only [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply] at hh
        simpa only [add_comm] using sub_eq_iff_eq_add.mp hh
      rw [pow_succ',Module.End.mul_apply,hc,ih,cartan_power_apply H F hf]
      simp only [map_add,map_smul,map_sub,← Module.End.mul_apply,← pow_succ',
        Nat.cast_add,Nat.cast_one]
      simp only [← mul_assoc,← pow_succ']
      module

end CodexAIGC.MixedHodge.Sl2Lefschetz
