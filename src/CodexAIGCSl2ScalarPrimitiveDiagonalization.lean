import CodexAIGCSl2FiniteSpectrum

/-! The scalar-primitive block case is derived by an actual ladder annihilator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def ladderCartan (H : Module.End ℝ V) (m : ℝ) : ℕ → Module.End ℝ V
  | 0 => 1
  | n+1 => spectralFactor H m * ladderCartan H (m-2) n

theorem rootFactor_intertwine (H E : Module.End ℝ V)
    (he : ⁅H,E⁆=(2:ℝ) • E) (r : ℝ) :
    E * spectralFactor H r = spectralFactor H (r+2) * E := by
  have hh : H*E=E*H+(2:ℝ) • E := by
    have he' : H*E-E*H=(2:ℝ) • E := he
    simpa only [add_comm] using sub_eq_iff_eq_add.mp he'
  simp only [spectralFactor,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  rw [hh]
  module

theorem rootLadder_intertwine (H E : Module.End ℝ V)
    (he : ⁅H,E⁆=(2:ℝ) • E) (r : ℝ) (n : ℕ) :
    E * ladderCartan H r n = ladderCartan H (r+2) n * E := by
  induction n generalizing r with
  | zero => simp [ladderCartan]
  | succ n ih =>
    simp only [ladderCartan]
    rw [← mul_assoc,rootFactor_intertwine H E he,mul_assoc,ih]
    have hr : r-2+2=r := by ring
    have hr' : r+2-2=r := by ring
    rw [hr,hr',mul_assoc]

theorem ladder_annihilates_of_scalar_primitive (H E : Module.End ℝ V)
    (he : ⁅H,E⁆=(2:ℝ) • E) (m : ℝ)
    (hp : ∀ v : V, E v=0 → H v=m • v) (n : ℕ)
    {v : V} (hv : (E^n) v=0) : (ladderCartan H m n) v=0 := by
  induction n generalizing v with
  | zero => simpa [ladderCartan] using hv
  | succ n ih =>
    have hev : (E^n) (E v)=0 := by
      simpa only [← Module.End.mul_apply,← pow_succ] using hv
    have hz : E ((ladderCartan H (m-2) n) v)=0 := by
      rw [← Module.End.mul_apply,rootLadder_intertwine H E he]
      have hm : m-2+2=m := by ring
      rw [hm,Module.End.mul_apply]
      exact ih hev
    simp only [ladderCartan,Module.End.mul_apply,spectralFactor,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,hp _ hz,sub_self]

theorem ladderCartan_eq_zero (H E : Module.End ℝ V)
    (he : ⁅H,E⁆=(2:ℝ) • E) (m : ℝ)
    (hp : ∀ v : V, E v=0 → H v=m • v) (n : ℕ) (hn : E^n=0) :
    ladderCartan H m n=0 := by
  ext v
  exact ladder_annihilates_of_scalar_primitive H E he m hp n (by rw [hn]; rfl)

end CodexAIGC.MixedHodge.Sl2Lefschetz
