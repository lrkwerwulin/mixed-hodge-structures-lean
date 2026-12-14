import CodexAIGCHardLefschetzLieConstruction
import CodexAIGCSl2PrimitiveCriterion
import CodexAIGCSl2PrimitiveSourceCompleteness

/-! Uniqueness of the actual Lie algebra extension of a hard Lefschetz
operator. The competing representation supplies no lowering hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem lieRepresentation_unique (G : HardLefschetzOperator D L)
    (ρ : RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ V) (hL : ρ ell = L)
    (hweight : ∀ k, ∀ x : D k, ρ b (x : V) = (k : ℝ) • (x : V)) :
    ρ = G.lieRepresentation := by
  have hB : ρ b = G.cartan := G.cartan_unique (ρ b) hweight
  letI : LieRingModule RealSl2 V := LieRingModule.compLieHom V ρ
  letI : LieModule ℝ RealSl2 V := LieModule.compLieHom V ρ
  have hE : raising (V := V) ell = L := hL
  have hΛ : ρ lambda = G.loweringOperator := by
    apply G.primitiveCoordinates_ext
    intro m a x
    have hxB : ⁅b, (x : V)⁆ = -(m : ℝ) • (x : V) := by
      change ρ b (x : V) = _
      rw [hB]
      have h := G.cartan_apply_degree (-(m : ℤ)) ⟨x, x.property.1⟩
      simpa only [Int.cast_neg, Int.cast_natCast] using h
    have hxΛ : ⁅lambda, (x : V)⁆ = 0 := by
      apply (book_primitive_iff_raising_power_zero m (x : V) hxB).mpr
      rw [hE]
      exact x.property.2
    rw [G.loweringOperator_chain_real]
    by_cases hx0 : (x : V) = 0
    · simp [hx0]
    · let P := bookPrimitiveVector hx0 hxΛ hxB
      have h := P.book_lowering_raising_power a.val
      change ρ lambda (((raising (V := V) ell) ^ a.val) (x : V)) = _ at h
      simpa only [hE, neg_neg] using h
  exact G.bookRelations.toLieHom_unique ρ hL hΛ hB

theorem existsUnique_lieRepresentation (G : HardLefschetzOperator D L) :
    ∃! ρ : RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ V,
      ρ ell = L ∧ ∀ k, ∀ x : D k, ρ b (x : V) = (k : ℝ) • (x : V) := by
  refine ⟨G.lieRepresentation, ⟨G.lieRepresentation_ell, G.lieRepresentation_weight⟩, ?_⟩
  intro ρ hρ
  exact G.lieRepresentation_unique ρ hρ.1 hρ.2

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
