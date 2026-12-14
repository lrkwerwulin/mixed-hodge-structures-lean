import CodexAIGCKahlerKahlerFormHodgeType
import CodexAIGCExteriorHodgeTypeMultiplication

/-! The genuine Kähler wedge operator shifts both Hodge indices by one.
Prepared source awaiting compilation. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

/-- Actual complex wedge by the actual Kähler form on homogeneous degrees. -/
def complexKahlerRaising (b : PairedFrame n M) (k : ℕ) :
    (⋀[ℂ]^k (Carrier M)) →ₗ[ℂ] (⋀[ℂ]^(2+k) (Carrier M)) :=
  (FieldExteriorPower.multiplication (K := ℂ) 2 k).comp
    (TensorProduct.mk ℂ (⋀[ℂ]^2 (Carrier M)) (⋀[ℂ]^k (Carrier M))
      (complexKahlerDegree b))

/-- Its ambient action is the actual exterior-algebra multiplication by omega. -/
theorem complexKahlerRaising_coe (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℂ]^k (Carrier M)) :
    (complexKahlerRaising b k x : ExteriorAlgebra ℂ (Carrier M)) =
      complexFrameKahlerForm b * (x : ExteriorAlgebra ℂ (Carrier M)) := by
  change (FieldExteriorPower.multiplication (K := ℂ) 2 k
    (complexKahlerDegree b ⊗ₜ[ℂ] x) : ExteriorAlgebra ℂ (Carrier M)) = _
  rw [FieldExteriorPower.multiplication_eq_graded]
  change (complexKahlerDegree b : ExteriorAlgebra ℂ (Carrier M)) *
    (x : ExteriorAlgebra ℂ (Carrier M)) = _
  rw [complexKahlerDegree_coe]

variable [FiniteDimensional ℝ M]

/-- The actual operator L=omega wedge shifts genuine (p,k-p) type to
(p+1,k+1-p); the target is obtained from the actual wedge Hodge morphism. -/
theorem complexKahlerRaising_mem_component (b : PairedFrame n M) (k : ℕ) (p : ℤ)
    {x : ⋀[ℂ]^k (Carrier M)}
    (hx : x ∈ (((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p)).map
      (exteriorComplexificationBasisEquiv b k).toLinearMap) :
    complexKahlerRaising b k x ∈
      (((framePureHodgeStructure b).toFieldPure.exteriorPower (2+k)).component (1+p)
        (1+(k:ℤ)-p)).map (exteriorComplexificationBasisEquiv b (2+k)).toLinearMap := by
  have homega := complexKahlerDegree_mem_one_one b
  have h := exterior_hodge_product_mem b (framePureHodgeStructure b).toFieldPure
    2 k 1 p (x := complexKahlerDegree b) (y := x)
    (by simpa using homega) (by simpa using hx)
  have hi : (((2+k:ℕ):ℤ)*1-(1+p)) = 1+(k:ℤ)-p := by push_cast; ring
  simpa only [complexKahlerRaising, LinearMap.comp_apply, TensorProduct.mk_apply, hi] using h

end CodexAIGC.MixedHodge.KahlerCovectorOperators