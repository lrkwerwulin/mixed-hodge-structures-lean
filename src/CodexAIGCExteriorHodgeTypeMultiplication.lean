import CodexAIGCExteriorComplexificationMultiplication
import CodexAIGCFieldExteriorGradedHodgeAlgebra

/-! Actual exterior multiplication adds Hodge bidegrees, on the genuine
complex exterior model identified by the scalar-extension comparison.
Prepared source awaiting compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {M I : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [LinearOrder I] {w : ℤ}

/-- Multiplication of genuine scalar-extended exterior Hodge components adds
both types. All preservation follows from the proved exterior Hodge morphism. -/
theorem exterior_hodge_product_mem (b : Module.Basis I ℝ M)
    (H : FieldPureHodgeStructure ℝ M w) (n m : ℕ) (p q : ℤ)
    {x : ⋀[ℂ]^n (Carrier M)} {y : ⋀[ℂ]^m (Carrier M)}
    (hx : x ∈ ((H.exteriorPower n).component p ((n:ℤ)*w-p)).map
      (exteriorComplexificationBasisEquiv b n).toLinearMap)
    (hy : y ∈ ((H.exteriorPower m).component q ((m:ℤ)*w-q)).map
      (exteriorComplexificationBasisEquiv b m).toLinearMap) :
    FieldExteriorPower.multiplication (K := ℂ) n m (x ⊗ₜ[ℂ] y) ∈
      ((H.exteriorPower (n+m)).component (p+q) (((n+m:ℕ):ℤ)*w-(p+q))).map
        (exteriorComplexificationBasisEquiv b (n+m)).toLinearMap := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  have ht : FieldTensor.tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] c) ∈
      ((H.exteriorPower n).tensor (H.exteriorPower m)).component (p+q)
        ((n:ℤ)*w+(m:ℤ)*w-(p+q)) := by
    rw [FieldPureHodgeStructure.tensor_component]
    have hinc : (tensorSubspace ((H.exteriorPower n).component p ((n:ℤ)*w-p))
        ((H.exteriorPower m).component q ((m:ℤ)*w-q))).map
        FieldTensor.tensorComplexificationEquiv.symm.toLinearMap ≤
        ⨆ i : ℤ × ℤ, ⨆ (_ : i.1+i.2=p+q),
          (tensorSubspace ((H.exteriorPower n).component i.1 ((n:ℤ)*w-i.1))
            ((H.exteriorPower m).component i.2 ((m:ℤ)*w-i.2))).map
            FieldTensor.tensorComplexificationEquiv.symm.toLinearMap :=
      le_iSup_of_le (p,q) (le_iSup_of_le rfl le_rfl)
    apply hinc
    refine ⟨a ⊗ₜ[ℂ] c, ?_, rfl⟩
    exact ⟨(⟨a,ha⟩ ⊗ₜ[ℂ] ⟨c,hc⟩), rfl⟩
  have hm := (H.exteriorPowerMultiplication n m).preserves_component (p+q)
    ((n:ℤ)*w+(m:ℤ)*w-(p+q)) ht
  have hweight : (((n+m:ℕ):ℤ)*w) = (n:ℤ)*w+(m:ℤ)*w := by push_cast; ring
  have hp : p+q + ((n:ℤ)*w+(m:ℤ)*w-(p+q)) = (n:ℤ)*w+(m:ℤ)*w := by ring
  have hm' : (FieldExteriorPower.multiplication (K := ℝ) n m).baseChange ℂ
      (FieldTensor.tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] c)) ∈
      (H.exteriorPower (n+m)).component (p+q) (((n+m:ℕ):ℤ)*w-(p+q)) := by
    rw [FieldPureHodgeStructure.component_on_weight _ _ _ (by rw [hweight]; exact hp)]
    rw [FieldPureHodgeStructure.component_on_weight _ _ _ hp] at hm
    simpa only [FieldPureHodgeStructure.reweight_hodge_step, FieldPureHodgeStructure.exteriorPowerMultiplication, hweight] using hm
  refine ⟨(FieldExteriorPower.multiplication (K := ℝ) n m).baseChange ℂ
    (FieldTensor.tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] c)), hm', ?_⟩
  exact LinearMap.congr_fun (exteriorComplexification_multiplication_square b n m)
    (a ⊗ₜ[ℂ] c)

end CodexAIGC.MixedHodge