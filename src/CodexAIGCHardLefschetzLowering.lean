import CodexAIGCHardLefschetzChainCoordinates
import CodexAIGCHardLefschetzCartan

/-! The actual lowering operator constructed from primitive coordinates.
Neither its existence nor its action is a field of the input data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
open scoped DirectSum
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def loweringOperator (G : HardLefschetzOperator D L) : Module.End ℝ V :=
  (DirectSum.toModule ℝ (Σ m : ℕ, Fin (m + 1)) V
    (fun i => ((i.2.val : ℝ) * ((i.1 - i.2.val + 1 : ℕ) : ℝ)) •
      G.chainMap i.1 (i.2.val - 1))).comp G.primitiveCoordinates.symm.toLinearMap

theorem loweringOperator_chain (G : HardLefschetzOperator D L) (m : ℕ)
    (a : Fin (m + 1)) (x : G.primitive m) :
    G.loweringOperator ((L ^ a.val) (x : V)) =
      ((a.val : ℝ) * ((m - a.val + 1 : ℕ) : ℝ)) •
        ((L ^ (a.val - 1)) (x : V)) := by
  rw [← G.primitiveCoordinates_lof ⟨m, a⟩ x]
  simp only [loweringOperator, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    DirectSum.toModule_lof, LinearMap.smul_apply, G.chainMap_apply]

theorem loweringOperator_primitive (G : HardLefschetzOperator D L) (m : ℕ)
    (x : G.primitive m) : G.loweringOperator (x : V) = 0 := by
  have h := G.loweringOperator_chain m ⟨0, by omega⟩ x
  simpa using h

omit [FiniteDimensional ℝ V] in
theorem cartan_chain (G : HardLefschetzOperator D L) (m a : ℕ)
    (x : G.primitive m) :
    G.cartan ((L ^ a) (x : V)) = (-(m : ℝ) + 2 * (a : ℝ)) •
      ((L ^ a) (x : V)) := by
  have h := G.cartan_apply_degree (-(m : ℤ) + 2 * (a : ℤ))
    ⟨(L ^ a) (x : V), G.power_mem a x.property.1⟩
  simpa only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_mul,
    Int.cast_ofNat] using h

theorem primitiveCoordinates_ext (G : HardLefschetzOperator D L)
    {f g : Module.End ℝ V}
    (h : ∀ m (a : Fin (m + 1)) (x : G.primitive m),
      f ((L ^ a.val) (x : V)) = g ((L ^ a.val) (x : V))) : f = g := by
  have he : f.comp G.primitiveCoordinates.toLinearMap =
      g.comp G.primitiveCoordinates.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      G.primitiveCoordinates_lof] using h i.1 i.2 x
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := G.primitiveCoordinates.surjective v
  exact LinearMap.congr_fun he x

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator

