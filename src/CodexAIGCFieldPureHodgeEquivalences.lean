import CodexAIGCFieldPolarizedSplitting

/-! Actual linear equivalences with Hodge morphisms in both directions.
Inverse preservation follows from the proved pure strictness theorem. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k : ℤ}

structure FieldPureHodgeEquiv (H : FieldPureHodgeStructure K V k)
    (J : FieldPureHodgeStructure K U k) where
  linearEquiv : V ≃ₗ[K] U
  preserves : H.hodge.Preserves J.hodge (linearEquiv.toLinearMap.baseChange ℂ)

namespace FieldPureHodgeEquiv
variable {H : FieldPureHodgeStructure K V k} {J : FieldPureHodgeStructure K U k}
def hom (e : FieldPureHodgeEquiv H J) : FieldPureHodgeMorphism H J :=
  ⟨e.linearEquiv.toLinearMap,e.preserves⟩
def inv (e : FieldPureHodgeEquiv H J) : FieldPureHodgeMorphism J H :=
  e.hom.inverse e.linearEquiv.bijective

theorem inv_comp_hom (e : FieldPureHodgeEquiv H J) :
    e.inv.comp e.hom = FieldPureHodgeMorphism.id H := by
  apply FieldPureHodgeMorphism.linear_ext
  ext x
  exact (LinearEquiv.ofBijective e.hom.linear e.linearEquiv.bijective).symm_apply_apply x

theorem hom_comp_inv (e : FieldPureHodgeEquiv H J) :
    e.hom.comp e.inv = FieldPureHodgeMorphism.id J := by
  apply FieldPureHodgeMorphism.linear_ext
  ext x
  exact (LinearEquiv.ofBijective e.hom.linear e.linearEquiv.bijective).apply_symm_apply x
end FieldPureHodgeEquiv
end CodexAIGC.MixedHodge
