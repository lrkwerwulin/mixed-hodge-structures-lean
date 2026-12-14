import CodexAIGCHardLefschetzLadderActions

/-! A genuine Lie algebra representation constructed from a hard Lefschetz
operator. This does not assert integration to an SL(2,R) group action. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def bookRelations (G : HardLefschetzOperator D L) :
    BookRelations L G.loweringOperator G.cartan where
  ell_lambda := by
    apply G.primitiveCoordinates_ext
    intro m a x
    change L (G.loweringOperator ((L ^ a.val) (x : V))) -
      G.loweringOperator (L ((L ^ a.val) (x : V))) = G.cartan ((L ^ a.val) (x : V))
    rw [G.raising_lowering_chain, G.lowering_raising_chain, G.cartan_chain]
    module
  ell_b := by
    apply internalLinear_ext D G.internal
    intro k x
    change L (G.cartan (x : V)) - G.cartan (L (x : V)) = -(2 • L (x : V))
    rw [G.cartan_apply_degree k x, map_smul,
      G.cartan_apply_degree (k + 2) ⟨L (x : V), G.raising_mem x.property⟩]
    simp only [Int.cast_add, Int.cast_ofNat]
    module
  lambda_b := by
    apply G.primitiveCoordinates_ext
    intro m a x
    change G.loweringOperator (G.cartan ((L ^ a.val) (x : V))) -
      G.cartan (G.loweringOperator ((L ^ a.val) (x : V))) =
        2 • G.loweringOperator ((L ^ a.val) (x : V))
    rw [G.cartan_chain, map_smul, G.loweringOperator_chain_real,
      map_smul, G.cartan_chain]
    by_cases ha : a.val = 0
    · simp [ha]
    · have hi : a.val - 1 + 1 = a.val := by omega
      have hr : ((a.val - 1 : ℕ) : ℝ) = (a.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hr]
      module

def lieRepresentation (G : HardLefschetzOperator D L) :
    RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ V := G.bookRelations.toLieHom

@[simp] theorem lieRepresentation_ell (G : HardLefschetzOperator D L) :
    G.lieRepresentation ell = L := G.bookRelations.toLieHom_ell

@[simp] theorem lieRepresentation_lambda (G : HardLefschetzOperator D L) :
    G.lieRepresentation lambda = G.loweringOperator := G.bookRelations.toLieHom_lambda

@[simp] theorem lieRepresentation_b (G : HardLefschetzOperator D L) :
    G.lieRepresentation b = G.cartan := G.bookRelations.toLieHom_b

theorem lieRepresentation_weight (G : HardLefschetzOperator D L)
    (k : ℤ) (x : D k) : G.lieRepresentation b (x : V) = (k : ℝ) • (x : V) := by
  rw [G.lieRepresentation_b]
  exact G.cartan_apply_degree k x

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
