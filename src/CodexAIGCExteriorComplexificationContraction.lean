import CodexAIGCExteriorComplexificationBasis
import CodexAIGCExteriorFieldDegreeContraction

/-! Actual scalar extension commutes with genuine interior contraction.
Prepared source awaiting compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {M I : Type*} [AddCommGroup M] [Module ℝ M] [LinearOrder I]

def complexifiedCovector (f : Module.Dual ℝ M) : Module.Dual ℂ (Carrier M) :=
  (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap.comp (f.baseChange ℂ)

@[simp] theorem complexifiedCovector_tmul (f : Module.Dual ℝ M) (z : ℂ) (v : M) :
    complexifiedCovector f (z ⊗ₜ[ℝ] v) = (f v : ℂ) * z := by
  simp [complexifiedCovector, LinearMap.baseChange_tmul,
    TensorProduct.AlgebraTensorModule.rid_tmul, Complex.real_smul]

/-- Compatibility with the actual degree-lowering contractions, not a
postulated comparison of contractions. -/
theorem exteriorComplexification_contraction_square (b : Module.Basis I ℝ M)
    (f : Module.Dual ℝ M) (k : ℕ) :
    (exteriorComplexificationBasisEquiv b k).toLinearMap.comp
      ((FieldExteriorContraction.degreeContraction f k).baseChange ℂ) =
    (FieldExteriorContraction.degreeContraction (complexifiedCovector f) k).comp
      (exteriorComplexificationBasisEquiv b (k+1)).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  let L : (⋀[ℝ]^(k+1) M) →ₗ[ℝ] (⋀[ℂ]^k (Carrier M)) :=
    (((exteriorComplexificationBasisEquiv b k).toLinearMap.comp
      ((FieldExteriorContraction.degreeContraction f k).baseChange ℂ)).restrictScalars ℝ).comp
        (TensorProduct.mk ℝ ℂ (⋀[ℝ]^(k+1) M) z)
  let R : (⋀[ℝ]^(k+1) M) →ₗ[ℝ] (⋀[ℂ]^k (Carrier M)) :=
    (((FieldExteriorContraction.degreeContraction (complexifiedCovector f) k).comp
      (exteriorComplexificationBasisEquiv b (k+1)).toLinearMap).restrictScalars ℝ).comp
        (TensorProduct.mk ℝ ℂ (⋀[ℝ]^(k+1) M) z)
  have h : L = R := by
    apply (b.exteriorPower (k+1)).ext
    intro s
    simp only [L,R, LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      TensorProduct.mk_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      LinearMap.baseChange_tmul, FieldExteriorContraction.degreeContraction_ιMulti,
      exteriorComplexificationBasisEquiv_ιMulti, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      map_sum, map_smul, complexifiedCovector_tmul, mul_one]
    simp only [LinearMapClass.map_smul_of_tower (exteriorComplexificationBasisEquiv b k),
      exteriorComplexificationBasisEquiv_ιMulti]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply]
    let c : ℝ := (-1:ℝ)^i.val * f (b (Set.powersetCard.ofFinEmbEquiv.symm s i))
    let v : ⋀[ℂ]^k (Carrier M) := exteriorPower.ιMulti ℂ k
      (fun a => (1:ℂ) ⊗ₜ[ℝ] b (Set.powersetCard.ofFinEmbEquiv.symm s (i.succAbove a)))
    have hc : ((-1:ℂ)^i.val * (f (b (Set.powersetCard.ofFinEmbEquiv.symm s i)):ℂ)) = (c:ℂ) := by
      dsimp [c]
      norm_cast
    rw [hc]
    change c • (z • v) = z • ((c:ℂ) • v)
    rw [← algebraMap_smul ℂ c (z • v)]
    exact smul_comm _ _ _
  exact LinearMap.congr_fun h x

end CodexAIGC.MixedHodge