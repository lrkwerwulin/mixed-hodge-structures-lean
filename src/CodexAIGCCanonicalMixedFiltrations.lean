import CodexAIGCCoefficientRationalizationCarrier
import CodexAIGCFieldMixedHodgeNumberComparison
import CodexAIGCRationalizedMixedStrictness

/-! Construct the coefficient mixed structure from the weight filtration
on the actual rationalized module and F on the actual C tensor_R V.
The only mathematical compatibility field is the source graded purity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CanonicalRationalization
variable (R : Subring ℝ) [HasField R]
  {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]

def fieldFiltration (F : DecreasingFiltration ℂ (ℂ ⊗[R] V)) :
    DecreasingFiltration ℂ (ℂ ⊗[Carrier R] (Carrier R ⊗[R] V)) :=
  F.comap (coefficientFieldComplexEquiv (R:=R) (K:=Carrier R)).toLinearMap
    coefficientFieldComplexEquiv.injective

def ofFiltrations (W : IncreasingFiltration (Carrier R) (Carrier R ⊗[R] V))
    (F : DecreasingFiltration ℂ (ℂ ⊗[R] V))
    (hpure : ∀ n : ℤ, IsRealPure n (inducedRealFieldGradedHodge W (fieldFiltration R F) n)) :
    MixedHodgeStructure R V where
  fieldHodge := { weight := W, hodge := fieldFiltration R F, graded_pure := hpure }

@[simp] theorem ofFiltrations_weight
    (W : IncreasingFiltration (Carrier R) (Carrier R ⊗[R] V))
    (F : DecreasingFiltration ℂ (ℂ ⊗[R] V))
    (hpure : ∀ n : ℤ, IsRealPure n (inducedRealFieldGradedHodge W (fieldFiltration R F) n)) :
    (ofFiltrations R W F hpure).weight=W := rfl

@[simp] theorem ofFiltrations_hodge_step
    (W : IncreasingFiltration (Carrier R) (Carrier R ⊗[R] V))
    (F : DecreasingFiltration ℂ (ℂ ⊗[R] V))
    (hpure : ∀ n : ℤ, IsRealPure n (inducedRealFieldGradedHodge W (fieldFiltration R F) n))
    (p : ℤ) : (ofFiltrations R W F hpure).hodge.step p=F.step p := by
  ext x
  change coefficientFieldComplexEquiv
    (coefficientFieldComplexEquiv.symm x) ∈ F.step p ↔ x∈F.step p
  simp

end CodexAIGC.MixedHodge.CanonicalRationalization
