import CodexAIGCHardLefschetzOperator

/-! The actual grading operator is derived from the internal integer
grading, independently of a lowering operator or a Lie representation. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
open scoped DirectSum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def gradingCoordinates (G : HardLefschetzOperator D L) : (⨁ k : ℤ, D k) ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap D) G.internal

theorem gradingCoordinates_lof (G : HardLefschetzOperator D L) (k : ℤ) (x : D k) :
    G.gradingCoordinates (DirectSum.lof ℝ ℤ (fun k => D k) k x) = (x : V) := by
  simp only [gradingCoordinates, LinearEquiv.ofBijective_apply, DirectSum.coeLinearMap_lof]

def cartan (G : HardLefschetzOperator D L) : Module.End ℝ V :=
  G.gradingCoordinates.toLinearMap.comp
    ((DirectSum.lmap (fun k : ℤ => (k : ℝ) • (LinearMap.id : D k →ₗ[ℝ] D k))).comp
      G.gradingCoordinates.symm.toLinearMap)

theorem cartan_apply_degree (G : HardLefschetzOperator D L) (k : ℤ) (x : D k) :
    G.cartan (x : V) = (k : ℝ) • (x : V) := by
  have hx : G.gradingCoordinates.symm (x : V) =
      DirectSum.lof ℝ ℤ (fun k => D k) k x := by
    apply G.gradingCoordinates.injective
    rw [LinearEquiv.apply_symm_apply, G.gradingCoordinates_lof]
  change G.gradingCoordinates ((DirectSum.lmap
    (fun k : ℤ => (k : ℝ) • (LinearMap.id : D k →ₗ[ℝ] D k)))
      (G.gradingCoordinates.symm (x : V))) = (k : ℝ) • (x : V)
  rw [hx, DirectSum.lmap_lof]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, G.gradingCoordinates_lof,
    Submodule.coe_smul]
theorem cartan_unique (G : HardLefschetzOperator D L) (B : Module.End ℝ V)
    (hB : ∀ k, ∀ x : D k, B (x : V) = (k : ℝ) • (x : V)) : B = G.cartan :=
  internalLinear_ext D G.internal (fun k x => (hB k x).trans (G.cartan_apply_degree k x).symm)

theorem cartan_raising_commutator (G : HardLefschetzOperator D L) :
    G.cartan.comp L - L.comp G.cartan = (2 : ℝ) • L := by
  apply internalLinear_ext D G.internal
  intro k x
  change G.cartan (L (x : V)) - L (G.cartan (x : V)) = (2 : ℝ) • L (x : V)
  rw [G.cartan_apply_degree (k + 2) ⟨L (x : V), G.raising_mem x.property⟩,
    G.cartan_apply_degree k x, map_smul]
  simp only [Int.cast_add, Int.cast_ofNat]
  module

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator

