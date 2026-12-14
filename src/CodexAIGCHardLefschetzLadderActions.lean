import CodexAIGCHardLefschetzLowering

/-! Both ladder composites are computed on the derived primitive
coordinates, before checking the Lie brackets. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem loweringOperator_chain_real (G : HardLefschetzOperator D L) (m : ℕ)
    (a : Fin (m + 1)) (x : G.primitive m) :
    G.loweringOperator ((L ^ a.val) (x : V)) =
      ((a.val : ℝ) * ((m : ℝ) - (a.val : ℝ) + 1)) •
        ((L ^ (a.val - 1)) (x : V)) := by
  rw [G.loweringOperator_chain, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (show a.val ≤ m by omega)]

theorem raising_lowering_chain (G : HardLefschetzOperator D L) (m : ℕ)
    (a : Fin (m + 1)) (x : G.primitive m) :
    L (G.loweringOperator ((L ^ a.val) (x : V))) =
      ((a.val : ℝ) * ((m : ℝ) - (a.val : ℝ) + 1)) •
        ((L ^ a.val) (x : V)) := by
  rw [G.loweringOperator_chain_real, map_smul]
  by_cases ha : a.val = 0
  · simp [ha]
  · have hi : a.val - 1 + 1 = a.val := by omega
    have he : L ((L ^ (a.val - 1)) (x : V)) = (L ^ a.val) (x : V) := by
      rw [← Module.End.mul_apply, ← pow_succ', hi]
    rw [he]

theorem lowering_raising_chain (G : HardLefschetzOperator D L) (m : ℕ)
    (a : Fin (m + 1)) (x : G.primitive m) :
    G.loweringOperator (L ((L ^ a.val) (x : V))) =
      (((a.val : ℝ) + 1) * ((m : ℝ) - (a.val : ℝ))) •
        ((L ^ a.val) (x : V)) := by
  by_cases ha : a.val < m
  · have h := G.loweringOperator_chain_real m ⟨a.val + 1, by omega⟩ x
    have he : L ((L ^ a.val) (x : V)) = (L ^ (a.val + 1)) (x : V) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [he]
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have ha' : a.val = m := by omega
    rw [ha']
    have he : L ((L ^ m) (x : V)) = (L ^ (m + 1)) (x : V) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [he]
    have hx : (L ^ (m + 1)) (x : V) = 0 := x.property.2
    rw [hx, map_zero, sub_self, mul_zero, zero_smul]

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator


