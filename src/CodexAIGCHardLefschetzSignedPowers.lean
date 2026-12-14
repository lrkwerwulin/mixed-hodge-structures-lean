import CodexAIGCHardLefschetzOperator

/-! The source's all-integer opposite-degree powers: negative exponents
mean the inverse of the specified positive-power equivalence. The ambient
raising map is never assumed globally invertible. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def degreeCast {i j : ℤ} (h : i = j) : D i ≃ₗ[ℝ] D j where
  toFun x := ⟨x, by simpa only [h] using x.property⟩
  invFun x := ⟨x, by simpa only [h] using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem degreeCast_coe {i j : ℤ} (h : i = j) (x : D i) :
    (degreeCast h x : V) = (x : V) := rfl

def signedPowerEquiv (G : HardLefschetzOperator D L) :
    (j : ℤ) → D (-j) ≃ₗ[ℝ] D j
  | .ofNat m => G.powerEquiv m
  | .negSucc n =>
      (degreeCast (show -Int.negSucc n = ((n + 1 : ℕ) : ℤ) by omega)).trans
        ((G.powerEquiv (n + 1)).symm.trans
          (degreeCast (show -((n + 1 : ℕ) : ℤ) = Int.negSucc n by omega)))

theorem signedPowerEquiv_nonnegative_apply (G : HardLefschetzOperator D L)
    (m : ℕ) (x : D (-(m : ℤ))) :
    (G.signedPowerEquiv (m : ℤ) x : V) = (L ^ m) (x : V) := G.powerEquiv_apply m x

theorem signedPowerEquiv_negative_inverse (G : HardLefschetzOperator D L)
    (n : ℕ) (x : D (-Int.negSucc n)) :
    (L ^ (n + 1)) (G.signedPowerEquiv (Int.negSucc n) x : V) = (x : V) := by
  exact G.power_inverse_apply (n + 1) (degreeCast (by omega) x)

theorem signedPowerEquiv_zero_apply (G : HardLefschetzOperator D L) (x : D 0) :
    (G.signedPowerEquiv 0 x : V) = (x : V) := by
  simpa using G.signedPowerEquiv_nonnegative_apply 0 x

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
