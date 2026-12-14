import CodexAIGCHardLefschetzPrimitiveSplit

/-! Actual primitive chains from hard Lefschetz data alone. Their
injectivity and termination do not presuppose a lowering operator. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def chainMap (G : HardLefschetzOperator D L) (m j : ℕ) :
    G.primitive m →ₗ[ℝ] V := (L ^ j).comp (G.primitive m).subtype

@[simp] theorem chainMap_apply (G : HardLefschetzOperator D L) (m j : ℕ)
    (x : G.primitive m) : G.chainMap m j x = (L ^ j) (x : V) := rfl

theorem chainMap_mem (G : HardLefschetzOperator D L) (m j : ℕ)
    (x : G.primitive m) : G.chainMap m j x ∈ D (-(m : ℤ) + 2 * (j : ℤ)) :=
  G.power_mem j x.property.1

theorem chainMap_injective (G : HardLefschetzOperator D L) (m j : ℕ)
    (hj : j ≤ m) : Function.Injective (G.chainMap m j) := by
  intro x y h
  apply Subtype.ext
  apply G.power_injective_on m x.property.1 y.property.1
  have hp := congrArg (fun v : V => (L ^ (m - j)) v) h
  change (L ^ (m - j)) ((L ^ j) (x : V)) =
    (L ^ (m - j)) ((L ^ j) (y : V)) at hp
  simpa only [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hj] using hp

theorem chainMap_top_succ_zero (G : HardLefschetzOperator D L) (m : ℕ)
    (x : G.primitive m) : G.chainMap m (m + 1) x = 0 := x.property.2

theorem chainMap_above_zero (G : HardLefschetzOperator D L) (m j : ℕ)
    (hj : m < j) (x : G.primitive m) : G.chainMap m j x = 0 := by
  have he : j = (j - (m + 1)) + (m + 1) := by omega
  change (L ^ j) (x : V) = 0
  rw [he, pow_add, Module.End.mul_apply]
  have hx : (L ^ (m + 1)) (x : V) = 0 := x.property.2
  rw [hx, map_zero]

def chainSpace (G : HardLefschetzOperator D L) (m j : ℕ) : Submodule ℝ V :=
  LinearMap.range (G.chainMap m j)

theorem chainSpace_le_degree (G : HardLefschetzOperator D L) (m j : ℕ) :
    G.chainSpace m j ≤ D (-(m : ℤ) + 2 * (j : ℤ)) := by
  rintro _ ⟨x, rfl⟩
  exact G.chainMap_mem m j x

theorem chainSpace_above_eq_bot (G : HardLefschetzOperator D L) (m j : ℕ)
    (hj : m < j) : G.chainSpace m j = ⊥ := by
  apply le_antisymm ?_ bot_le
  rintro _ ⟨x, rfl⟩
  rw [G.chainMap_above_zero m j hj]
  exact Submodule.zero_mem _

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
