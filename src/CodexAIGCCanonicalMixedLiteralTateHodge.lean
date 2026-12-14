import CodexAIGCCanonicalMixedLiteralTate
import CodexAIGCRationalizedMixedMorphisms

/-! Prepared: the independent retained-coefficient Tate structure has the
literal native-complex Hodge shift, derived through scalar associativity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CanonicalMixedTate
open CategoryTheory
variable (R : Subring ℝ) [CanonicalRationalization.HasField R]
  [IsNoetherianRing R] (k : ℤ) (V : Type*)
  [AddCommGroup V] [Module R V] [Module.Finite R V]

omit [IsNoetherianRing R] in
theorem literalTate_hodge_step (H : CanonicalRationalization.MixedHodgeStructure R V)
    (p : ℤ) : (literalTate R k V H).hodge.step p =
    (H.hodge.step (p+k)).comap
      ((IntegerTateTensor.basisEquiv R k (ModuleCat.of R V)).toLinearMap.baseChange ℂ) := by
  ext x
  let b := (IntegerTateTensor.basisEquiv R k (ModuleCat.of R V)).toLinearMap
  let K := CanonicalRationalization.Carrier R
  change (b.baseChange K).baseChange ℂ ((coefficientFieldComplexEquiv (K:=K)).symm x) ∈
      H.fieldHodge.hodge.step (p+k) ↔
    (coefficientFieldComplexEquiv (K:=K)).symm (b.baseChange ℂ x) ∈
      H.fieldHodge.hodge.step (p+k)
  rw [coefficientFieldComplexEquiv_symm_naturality]

end CodexAIGC.MixedHodge.CanonicalMixedTate