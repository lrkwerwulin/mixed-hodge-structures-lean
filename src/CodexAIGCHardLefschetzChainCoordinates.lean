import CodexAIGCHardLefschetzDegreeDecomposition
import CodexAIGCHardLefschetzChainIndex

/-! Genuine primitive-vector coordinates, before constructing the lowering
operator. The coordinate isomorphism is derived, not supplied as data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
open scoped DirectSum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem degreeChain_negative_nat (G : HardLefschetzOperator D L) (n j : ℕ) :
    G.degreeChain (-(n : ℤ)) j = G.negativeChain n j := by
  cases n with
  | zero =>
      change (G.negativeChain 0 j).map LinearMap.id = G.negativeChain 0 j
      exact Submodule.map_id _
  | succ n => rfl

theorem chainSpace_eq_degreeChain (G : HardLefschetzOperator D L)
    (i : Σ m : ℕ, Fin (m + 1)) :
    G.chainSpace i.1 i.2.val =
      G.degreeChain (hardChainDegreeIndex i).1 (hardChainDegreeIndex i).2 := by
  rcases i with ⟨m, a⟩
  have ha := a.isLt
  by_cases h : 2 * a.val ≤ m
  · have he : hardChainDegreeIndex ⟨m, a⟩ = (-((m - 2 * a.val : ℕ) : ℤ), a.val) := by
      apply Prod.ext <;> simp only [hardChainDegreeIndex] <;> omega
    rw [he, G.degreeChain_negative_nat]
    change G.chainSpace m a.val = G.chainSpace (m - 2 * a.val + 2 * a.val) a.val
    congr 1
    omega
  · have he : hardChainDegreeIndex ⟨m, a⟩ =
        (((2 * a.val - m : ℕ) : ℤ), m - a.val) := by
      apply Prod.ext <;> simp only [hardChainDegreeIndex] <;> omega
    rw [he]
    change G.chainSpace m a.val = G.positiveChain (2 * a.val - m) (m - a.val)
    rw [G.positiveChain_eq_power]
    congr 1 <;> omega

variable [FiniteDimensional ℝ V]

theorem primitiveChains_internal (G : HardLefschetzOperator D L) :
    DirectSum.IsInternal (fun i : Σ m : ℕ, Fin (m + 1) => G.chainSpace i.1 i.2.val) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · simp_rw [G.chainSpace_eq_degreeChain]
    exact G.degreeChains_internal.submodule_iSupIndep.comp hardChainDegreeIndex_injective
  · simp_rw [G.chainSpace_eq_degreeChain]
    rw [hardChainDegreeIndex_surjective.iSup_comp
      (fun i : ℤ × ℕ => G.degreeChain i.1 i.2)]
    exact G.degreeChains_internal.submodule_iSup_eq_top

def chainImageEquiv (G : HardLefschetzOperator D L) (m : ℕ) (a : Fin (m + 1)) :
    G.primitive m ≃ₗ[ℝ] G.chainSpace m a.val :=
  LinearEquiv.ofInjective (G.chainMap m a.val) (G.chainMap_injective m a.val (by omega))

def primitiveCoordinates (G : HardLefschetzOperator D L) :
    (⨁ i : Σ m : ℕ, Fin (m + 1), G.primitive i.1) ≃ₗ[ℝ] V :=
  (DirectSum.congrLinearEquiv (fun i => G.chainImageEquiv i.1 i.2)).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) G.primitiveChains_internal)

theorem primitiveCoordinates_lof (G : HardLefschetzOperator D L)
    (i : Σ m : ℕ, Fin (m + 1)) (x : G.primitive i.1) :
    G.primitiveCoordinates (DirectSum.lof ℝ (Σ m : ℕ, Fin (m + 1))
      (fun i => G.primitive i.1) i x) = (L ^ i.2.val) (x : V) := by
  simp only [primitiveCoordinates, LinearEquiv.trans_apply,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof,
    LinearEquiv.ofBijective_apply, DirectSum.coeLinearMap_lof]
  rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator

