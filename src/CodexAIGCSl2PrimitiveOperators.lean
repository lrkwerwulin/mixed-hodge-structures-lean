import CodexAIGCSl2Nilpotency

/-! Operator identities on the entire primitive kernel, before choosing eigenvectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem commutator_apply_eq (H E : Module.End ℝ V) (c : ℝ)
    (h : ⁅H,E⁆=c • E) (v : V) : H (E v)=E (H v)+c • E v := by
  have hh := LinearMap.congr_fun h v
  simp only [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
    LinearMap.smul_apply] at hh
  simpa only [add_comm] using sub_eq_iff_eq_add.mp hh

theorem primitive_cartan_mem (H E : Module.End ℝ V)
    (he : ⁅H,E⁆=(2:ℝ) • E) {v : V} (hv : E v=0) : E (H v)=0 := by
  have hh := commutator_apply_eq H E 2 he v
  rw [hv,map_zero,smul_zero,add_zero] at hh
  exact hh.symm

theorem cartan_power_apply (H F : Module.End ℝ V)
    (hf : ⁅H,F⁆=(-2:ℝ) • F) (n : ℕ) (v : V) :
    H ((F^n) v)=(F^n) (H v) - (2*(n:ℝ)) • ((F^n) v) := by
  have hh := commutator_apply_eq H (F^n) ((n:ℝ)*(-2))
    (commutator_power H F (-2) hf n) v
  rw [hh]
  module

theorem primitive_lowering_power (H E F : Module.End ℝ V)
    (hef : ⁅E,F⁆=H) (hf : ⁅H,F⁆=(-2:ℝ) • F)
    {v : V} (hv : E v=0) (n : ℕ) :
    E ((F^(n+1)) v)=((n+1:ℕ):ℝ) • ((F^n) (H v-(n:ℝ) • v)) := by
  induction n with
  | zero =>
    have hh := LinearMap.congr_fun hef v
    simpa [Ring.lie_def,Module.End.mul_apply,hv] using hh
  | succ n ih =>
    have hc : E (F ((F^(n+1)) v))=
        F (E ((F^(n+1)) v))+H ((F^(n+1)) v) := by
      have hh := LinearMap.congr_fun hef ((F^(n+1)) v)
      simp only [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply] at hh
      simpa only [add_comm] using sub_eq_iff_eq_add.mp hh
    rw [pow_succ',Module.End.mul_apply,hc,ih,cartan_power_apply H F hf]
    simp only [map_smul,map_sub,← Module.End.mul_apply,← pow_succ',
      Nat.cast_add,Nat.cast_one]
    simp only [← mul_assoc,← pow_succ']
    module

end CodexAIGC.MixedHodge.Sl2Lefschetz
