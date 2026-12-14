import CodexAIGCKahlerKahlerFormHodgeType

/-! The actual real Kähler form complexifies to the actual type-(1,1) vector.
Prepared source awaiting compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

/-- The actual real degree-two paired-frame exterior Kähler vector. -/
def realKahlerDegree (b : PairedFrame n M) : ⋀[ℝ]^2 M :=
  ∑ a : Fin n, exteriorPower.ιMulti ℝ 2 ![b (a,0), b (a,1)]

/-- Its ambient exterior-algebra value is exactly the original real Kähler form. -/
theorem realKahlerDegree_coe (b : PairedFrame n M) :
    (realKahlerDegree b : ExteriorAlgebra ℝ M) = frameKahlerForm b := by
  simp [realKahlerDegree, frameKahlerForm, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, Matrix.vecTail, Function.comp_def]

/-- The actual scalar-extension comparison sends the original real form to the
actual complex form, rather than introducing an unrelated type-labelled form. -/
theorem realKahlerDegree_complexification (b : PairedFrame n M) :
    exteriorComplexificationBasisEquiv b 2 (1 ⊗ₜ[ℝ] realKahlerDegree b) =
      complexKahlerDegree b := by
  apply Subtype.ext
  rw [complexKahlerDegree_coe]
  simp [realKahlerDegree, TensorProduct.tmul_sum,
    exteriorComplexificationBasisEquiv_ιMulti, complexFrameKahlerForm,
    complexFrameBasis, Module.Basis.baseChange_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, Matrix.vecTail, Function.comp_def]

variable [FiniteDimensional ℝ M]

/-- The actual complexification of the original real Kähler form has genuine
Hodge bidegree (1,1). -/
theorem realKahlerDegree_mem_one_one (b : PairedFrame n M) :
    (1 : ℂ) ⊗ₜ[ℝ] realKahlerDegree b ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower 2).component 1 1 := by
  have h := complexKahlerDegree_mem_one_one b
  obtain ⟨z,hz,he⟩ := h
  have he' : z = (1 : ℂ) ⊗ₜ[ℝ] realKahlerDegree b :=
    (exteriorComplexificationBasisEquiv b 2).injective
      (he.trans (realKahlerDegree_complexification b).symm)
  rw [← he']
  exact hz

end CodexAIGC.MixedHodge.KahlerCovectorOperators