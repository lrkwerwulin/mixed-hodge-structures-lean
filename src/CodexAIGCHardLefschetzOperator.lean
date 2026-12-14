import CodexAIGCGradedSl2Representation

/-! Data for the Lie-algebra construction in Corollary 1.25. No lowering
operator or representation is included in these data. Negative powers in
the source are represented by inverses of the specified positive powers. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure HardLefschetzOperator (D : ℤ → Submodule ℝ V) (L : Module.End ℝ V) where
  internal : DirectSum.IsInternal D
  degree_two : ∀ k, (D k).map L ≤ D (k + 2)
  powerEquiv : ∀ m : ℕ, D (-(m : ℤ)) ≃ₗ[ℝ] D (m : ℤ)
  powerEquiv_apply : ∀ (m : ℕ) (x : D (-(m : ℤ))),
    (powerEquiv m x : V) = (L ^ m) (x : V)

namespace HardLefschetzOperator
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem raising_mem (G : HardLefschetzOperator D L) {k : ℤ} {x : V}
    (hx : x ∈ D k) : L x ∈ D (k + 2) :=
  G.degree_two k ⟨x, hx, rfl⟩

theorem power_mem (G : HardLefschetzOperator D L) (a : ℕ)
    {k : ℤ} {x : V} (hx : x ∈ D k) :
    (L ^ a) x ∈ D (k + 2 * (a : ℤ)) := by
  induction a with
  | zero => simpa using hx
  | succ a ih =>
    have h := G.raising_mem ih
    simpa only [pow_succ', Module.End.mul_apply, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_assoc] using h

theorem power_injective_on (G : HardLefschetzOperator D L) (m : ℕ)
    {x y : V} (hx : x ∈ D (-(m : ℤ))) (hy : y ∈ D (-(m : ℤ)))
    (h : (L ^ m) x = (L ^ m) y) : x = y := by
  have he : G.powerEquiv m ⟨x, hx⟩ = G.powerEquiv m ⟨y, hy⟩ := by
    apply Subtype.ext
    simpa only [G.powerEquiv_apply] using h
  exact congrArg Subtype.val ((G.powerEquiv m).injective he)

theorem power_inverse_apply (G : HardLefschetzOperator D L) (m : ℕ)
    (y : D (m : ℤ)) :
    (L ^ m) ((G.powerEquiv m).symm y : V) = (y : V) := by
  rw [← G.powerEquiv_apply]
  exact congrArg Subtype.val ((G.powerEquiv m).apply_symm_apply y)

def primitive (_G : HardLefschetzOperator D L) (m : ℕ) : Submodule ℝ V :=
  D (-(m : ℤ)) ⊓ (L ^ (m + 1)).ker

def previousImage (_G : HardLefschetzOperator D L) (m : ℕ) : Submodule ℝ V :=
  (D (-(m : ℤ) - 2)).map L

theorem previousImage_le (G : HardLefschetzOperator D L) (m : ℕ) :
    G.previousImage m ≤ D (-(m : ℤ)) := by
  have h := G.degree_two (-(m : ℤ) - 2)
  simpa only [previousImage, sub_add_cancel] using h

end HardLefschetzOperator
end CodexAIGC.MixedHodge.Sl2Lefschetz

