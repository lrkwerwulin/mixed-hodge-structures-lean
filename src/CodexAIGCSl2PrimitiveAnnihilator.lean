import CodexAIGCSl2PrimitiveOperators

/-! A squarefree falling-factor operator annihilates the whole primitive kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def fallingCartan (H : Module.End ℝ V) : ℕ → Module.End ℝ V
  | 0 => 1
  | n+1 => fallingCartan H n * (H-(n:ℝ) • 1)

theorem primitive_iterated_lowering (H E F : Module.End ℝ V)
    (hef : ⁅E,F⁆=H) (he : ⁅H,E⁆=(2:ℝ) • E) (hf : ⁅H,F⁆=(-2:ℝ) • F)
    {v : V} (hv : E v=0) (n : ℕ) :
    (E^n) ((F^n) v)=(n.factorial:ℝ) • (fallingCartan H n) v := by
  induction n generalizing v with
  | zero => simp [fallingCartan]
  | succ n ih =>
    have hp : E (H v-(n:ℝ) • v)=0 := by
      simp only [map_sub,map_smul,primitive_cartan_mem H E he hv,hv,smul_zero,sub_zero]
    rw [pow_succ,Module.End.mul_apply,primitive_lowering_power H E F hef hf hv n,
      map_smul,ih hp]
    simp only [fallingCartan,Nat.factorial_succ,Nat.cast_mul,smul_smul,
      Module.End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply]

theorem fallingCartan_annihilates_primitive (H E F : Module.End ℝ V)
    (hef : ⁅E,F⁆=H) (he : ⁅H,E⁆=(2:ℝ) • E) (hf : ⁅H,F⁆=(-2:ℝ) • F)
    (n : ℕ) (hn : F^n=0) {v : V} (hv : E v=0) :
    (fallingCartan H n) v=0 := by
  have hh := primitive_iterated_lowering H E F hef he hf hv n
  rw [hn,LinearMap.zero_apply,map_zero] at hh
  have hfac : (n.factorial:ℝ)≠0 := by exact_mod_cast n.factorial_ne_zero
  exact (smul_eq_zero.mp hh.symm).resolve_left hfac

end CodexAIGC.MixedHodge.Sl2Lefschetz
