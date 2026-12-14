import CodexAIGCSl2PrimitiveStrings
import CodexAIGCSl2BookBasis

/-! Powers of the book raising operator commute with genuine Lie morphisms. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V T : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]
  [AddCommGroup T] [Module ℝ T] [LieRingModule RealSl2 T] [LieModule ℝ RealSl2 T]

theorem lieMap_raising_pow (f : V →ₗ⁅ℝ,RealSl2⁆ T) (n : ℕ) (v : V) :
    f (((raising ell)^n) v)=((raising ell)^n) (f v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    change f ⁅ell,((raising ell)^n) v⁆=⁅ell,((raising ell)^n) (f v)⁆
    rw [f.map_lie,ih]

end CodexAIGC.MixedHodge.Sl2Lefschetz
