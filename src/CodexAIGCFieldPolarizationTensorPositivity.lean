import CodexAIGCFieldPolarizationInnerProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldPolarization
open FieldComplexification
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k l : ℤ}
  {H : FieldPureHodgeStructure K V k} {G : FieldPureHodgeStructure K U l}
@[implicit_reducible] def tensorInnerCore (P : FieldPolarization H) (Q : FieldPolarization G) :
    InnerProductSpace.Core ℂ ((Carrier (K:=K) V) ⊗[ℂ] (Carrier (K:=K) U)) := by
  letI : NormedAddCommGroup (Carrier (K:=K) V) := P.innerCore.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (Carrier (K:=K) V) := InnerProductSpace.ofCore P.innerCore.toCore
  letI : NormedAddCommGroup (Carrier (K:=K) U) := Q.innerCore.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (Carrier (K:=K) U) := InnerProductSpace.ofCore Q.innerCore.toCore
  exact InnerProductSpace.toCore
@[simp] theorem tensorInnerCore_tmul (P : FieldPolarization H) (Q : FieldPolarization G)
    (x x' : Carrier (K:=K) V) (y y' : Carrier (K:=K) U) :
    (P.tensorInnerCore Q).inner (x ⊗ₜ[ℂ] y) (x' ⊗ₜ[ℂ] y') =
      fieldWeilHermitian H P.form x' x * fieldWeilHermitian G Q.form y' y := rfl
/-- Positivity on all tensors, not just pure tensors, follows from the genuine
mathlib tensor-product inner-product construction. -/
theorem tensorInnerCore_positive (P : FieldPolarization H) (Q : FieldPolarization G) :
    IsPositiveHermitian (fun x y => (P.tensorInnerCore Q).inner y x) := by
  letI : NormedAddCommGroup ((Carrier (K:=K) V) ⊗[ℂ] (Carrier (K:=K) U)) :=
    (P.tensorInnerCore Q).toNormedAddCommGroup
  letI : InnerProductSpace ℂ ((Carrier (K:=K) V) ⊗[ℂ] (Carrier (K:=K) U)) :=
    InnerProductSpace.ofCore (P.tensorInnerCore Q).toCore
  constructor
  · intro x y
    exact (P.tensorInnerCore Q).conj_inner_symm y x |>.symm
  · intro x hx
    change 0 < RCLike.re (inner ℂ x x)
    rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
end CodexAIGC.MixedHodge.FieldPolarization