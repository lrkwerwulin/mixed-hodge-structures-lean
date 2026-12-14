import CodexAIGCHardLefschetzOperator

/-! The primitive splitting is derived using the inverse of the actual
opposite-degree power map, without a lowering operator. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem primitive_previousImage_disjoint (G : HardLefschetzOperator D L) (m : ℕ) :
    Disjoint (G.primitive m) (G.previousImage m) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hxi
  obtain ⟨u, hu, rfl⟩ := hxi
  have hz : (L ^ (m + 2)) u = 0 := by
    have h := hx.2
    change (L ^ (m + 1)) (L u) = 0 at h
    simpa only [show m + 2 = (m + 1) + 1 by omega, pow_succ,
      Module.End.mul_apply] using h
  have hu' : u ∈ D (-((m + 2 : ℕ) : ℤ)) := by
    change u ∈ D (-(m : ℤ) - 2) at hu
    simpa only [Nat.cast_add, Nat.cast_ofNat, neg_add, sub_eq_add_neg] using hu
  have hu0 := G.power_injective_on (m + 2) hu' (D _).zero_mem
    (by simpa using hz)
  simp [hu0]

theorem primitive_previousImage_decompose (G : HardLefschetzOperator D L)
    (m : ℕ) {x : V} (hx : x ∈ D (-(m : ℤ))) :
    ∃ p ∈ G.primitive m, ∃ y ∈ G.previousImage m, x = p + y := by
  have ht : (L ^ (m + 1)) x ∈ D ((m + 2 : ℕ) : ℤ) := by
    have h := G.power_mem (m + 1) hx
    have hi : -(m : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := by push_cast; omega
    rw [hi] at h
    exact h
  let u : D (-((m + 2 : ℕ) : ℤ)) :=
    (G.powerEquiv (m + 2)).symm ⟨(L ^ (m + 1)) x, ht⟩
  have hu : (u : V) ∈ D (-(m : ℤ) - 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, neg_add, sub_eq_add_neg] using u.property
  have hLu : L (u : V) ∈ G.previousImage m := ⟨u, hu, rfl⟩
  have hp : x - L (u : V) ∈ G.primitive m := by
    refine ⟨(D _).sub_mem hx (G.previousImage_le m hLu), ?_⟩
    change (L ^ (m + 1)) (x - L (u : V)) = 0
    rw [map_sub]
    have hpow : (L ^ (m + 1)) (L (u : V)) = (L ^ (m + 1)) x := by
      have h : (L ^ (m + 2)) (u : V) = (L ^ (m + 1)) x :=
        G.power_inverse_apply (m + 2) ⟨(L ^ (m + 1)) x, ht⟩
      simpa only [show m + 2 = (m + 1) + 1 by omega, pow_succ,
        Module.End.mul_apply] using h
    rw [hpow, sub_self]
  exact ⟨x - L (u : V), hp, L (u : V), hLu, by abel⟩

theorem primitive_sup_previousImage (G : HardLefschetzOperator D L) (m : ℕ) :
    G.primitive m ⊔ G.previousImage m = D (-(m : ℤ)) := by
  apply le_antisymm
  · exact sup_le inf_le_left (G.previousImage_le m)
  · intro x hx
    obtain ⟨p, hp, y, hy, rfl⟩ := G.primitive_previousImage_decompose m hx
    exact Submodule.mem_sup.mpr ⟨p, hp, y, hy, rfl⟩

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator


