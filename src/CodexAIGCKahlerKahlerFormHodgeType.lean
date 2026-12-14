import CodexAIGCKahlerCovectorHodge
import CodexAIGCRealFieldPureBridge
import CodexAIGCKahlerComplexKahlerForm
import CodexAIGCExteriorComplexificationProjection

/-! The genuine paired-frame Kähler exterior form has actual Hodge type (1,1).
Prepared source awaiting compilation. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

/-- Sum of the genuine holomorphic/antiholomorphic exterior pairs. -/
def polarizedKahlerDegree (b : PairedFrame n M) : ⋀[ℂ]^2 (Carrier M) :=
  ∑ a : Fin n, exteriorPower.ιMulti ℂ 2 ![holomorphicFrame b a, antiholomorphicFrame b a]

/-- The actual degree-two Kähler form, normalized by the proved polarization coefficient. -/
def complexKahlerDegree (b : PairedFrame n M) : ⋀[ℂ]^2 (Carrier M) :=
  (2 * Complex.I)⁻¹ • polarizedKahlerDegree b

private theorem wedge_two_coe (x y : Carrier M) :
    (exteriorPower.ιMulti ℂ 2 ![x,y] : ExteriorAlgebra ℂ (Carrier M)) =
      ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y := by
  simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply]

/-- This normalized degree-two vector is exactly the previously defined actual
complex exterior Kähler form; no independent type-labelled vector is introduced. -/
theorem complexKahlerDegree_coe (b : PairedFrame n M) :
    (complexKahlerDegree b : ExteriorAlgebra ℂ (Carrier M)) = complexFrameKahlerForm b := by
  change (2 * Complex.I)⁻¹ •
    ((∑ a : Fin n, exteriorPower.ιMulti ℂ 2 ![holomorphicFrame b a,
      antiholomorphicFrame b a] : ⋀[ℂ]^2 (Carrier M)) : ExteriorAlgebra ℂ (Carrier M)) = _
  simp only [Submodule.coe_sum, wedge_two_coe]
  rw [polarized_kahler_form, smul_smul]
  have h : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [inv_mul_cancel₀ h, one_smul]

variable [FiniteDimensional ℝ M]

/-- Actual summed-type exterior membership, using the genuine alternating
projection and the proved scalar-extension comparison. -/
theorem polarizedKahlerDegree_mem_one_one (b : PairedFrame n M) :
    polarizedKahlerDegree b ∈
      (((framePureHodgeStructure b).toFieldPure.exteriorPower 2).component 1 1).map
        (exteriorComplexificationBasisEquiv b 2).toLinearMap := by
  apply Submodule.sum_mem
  intro a _
  have hx : ∀ i : Fin 2, (![holomorphicFrame b a, antiholomorphicFrame b a] i) ∈
      (framePureHodgeStructure b).toFieldPure.component (![1,0] i) (1-![1,0] i) := by
    intro i
    fin_cases i
    · change holomorphicFrame b a ∈ (framePureHodgeStructure b).toFieldPure.component 1 0
      rw [RealPureHodgeStructure.toFieldPure_component, framePureHodgeStructure_component_one_zero]
      exact Submodule.subset_span ⟨a,rfl⟩
    · change antiholomorphicFrame b a ∈ (framePureHodgeStructure b).toFieldPure.component 0 1
      rw [RealPureHodgeStructure.toFieldPure_component, framePureHodgeStructure_component_zero_one]
      exact Submodule.subset_span ⟨a,rfl⟩
  have h := exterior_wedge_mem_component_image b (framePureHodgeStructure b).toFieldPure 2
    (![1,0] : Fin 2 → ℤ) ![holomorphicFrame b a, antiholomorphicFrame b a] hx
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero, Nat.cast_ofNat, mul_one, show (2:ℤ)-1=1 by omega] using h

/-- The true paired-frame Kähler form lies in its actual (1,1) Hodge component. -/
theorem complexKahlerDegree_mem_one_one (b : PairedFrame n M) :
    complexKahlerDegree b ∈
      (((framePureHodgeStructure b).toFieldPure.exteriorPower 2).component 1 1).map
        (exteriorComplexificationBasisEquiv b 2).toLinearMap :=
  Submodule.smul_mem _ _ (polarizedKahlerDegree_mem_one_one b)

end CodexAIGC.MixedHodge.KahlerCovectorOperators