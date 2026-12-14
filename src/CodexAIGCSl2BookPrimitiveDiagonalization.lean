import CodexAIGCSl2PrimitiveDiagonalization

/-! Actual real matrix-sl2 primitive decomposition, with the book sign B=-H. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem book_cartan_lowering_relation :
    ⁅LieModule.toEnd ℝ RealSl2 V (-b),LieModule.toEnd ℝ RealSl2 V lambda⁆=
      (2:ℝ) • LieModule.toEnd ℝ RealSl2 V lambda := by
  simpa only [LieHom.map_lie,map_smul] using
    congrArg (LieModule.toEnd ℝ RealSl2 V) (bookBasis_triple.lie_h_e_smul (R := ℝ))

def bookPrimitiveCartan : Module.End ℝ (primitiveSpace (V := V) lambda) :=
  primitiveCartan (LieModule.toEnd ℝ RealSl2 V (-b))
    (LieModule.toEnd ℝ RealSl2 V lambda) book_cartan_lowering_relation

theorem book_primitive_integer_decomposition :
    ∃ n : ℕ, (⨆ j ∈ Finset.range n,
      (bookPrimitiveCartan (V := V)).eigenspace (j:ℝ))=⊤ := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  have hef : ⁅ρ lambda,ρ ell⁆=ρ (-b) := by
    simpa only [LieHom.map_lie] using congrArg ρ bookBasis_triple.lie_e_f
  have hf : ⁅ρ (-b),ρ ell⁆=(-2:ℝ) • ρ ell := by
    simpa only [LieHom.map_lie,map_neg,map_smul,neg_smul] using
      congrArg ρ (bookBasis_triple.lie_lie_smul_f (R := ℝ))
  exact primitiveCartan_integer_decomposition (ρ (-b)) (ρ lambda) (ρ ell)
    hef book_cartan_lowering_relation hf book_raising_isNilpotent

end CodexAIGC.MixedHodge.Sl2Lefschetz
