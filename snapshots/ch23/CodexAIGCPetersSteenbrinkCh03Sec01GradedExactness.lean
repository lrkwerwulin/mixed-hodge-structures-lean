import CodexAIGCFieldGradedExactness
import CodexAIGCRationalizedMixedStrictness
import CodexAIGCCanonicalRationalization
import CodexAIGCCanonicalCoefficientFlatness

/-! Corollary 3.8 on the retained coefficient modules. Exactness here
is exactness of the actual induced graded maps, not just equality of
dimensions or Hodge polynomials. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {V U T : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]
  {H : CanonicalRationalization.MixedHodgeStructure R V}
  {G : CanonicalRationalization.MixedHodgeStructure R U}
  {J : CanonicalRationalization.MixedHodgeStructure R T}

/-- The actual induced map on Gr_F of the original module's
complexification C tensor_R V. -/
def originalHodgeGradedMap (f : RationalizedCoefficientMixedHodgeMorphism H G) (p : ℤ) :
    H.hodge.Graded p →ₗ[ℂ] G.hodge.Graded p :=
  H.hodge.gradedLinear G.hodge (f.linear.baseChange ℂ) f.preserves_hodge p

/-- Corollary 3.8, all three displayed exact sequences, for an exact
pair on the original R modules. Weight grades use the actual R⊗Q
carrier; Hodge grades use the original complexification. -/
theorem corollary_3_8_gradedExact
    (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (g : RationalizedCoefficientMixedHodgeMorphism G J)
    (he : Function.Exact f.linear g.linear) (k p : ℤ) :
    Function.Exact (f.fieldMorphism.gradedLinear k) (g.fieldMorphism.gradedLinear k) ∧
      Function.Exact (originalHodgeGradedMap f p) (originalHodgeGradedMap g p) ∧
      Function.Exact (f.fieldMorphism.bigradedLinear k p)
        (g.fieldMorphism.bigradedLinear k p) := by
  letI := CanonicalRationalization.rationalization_flat R
  letI := CanonicalRationalization.complex_flat R
  have hK : Function.Exact (f.linear.baseChange (CanonicalRationalization.Carrier R))
      (g.linear.baseChange (CanonicalRationalization.Carrier R)) :=
    Module.Flat.lTensor_exact (CanonicalRationalization.Carrier R) he
  refine ⟨f.fieldMorphism.gradedLinear_exact g.fieldMorphism hK k, ?_,
    f.fieldMorphism.bigradedLinear_exact g.fieldMorphism hK k p⟩
  exact DecreasingFiltration.gradedLinear_exact H.hodge G.hodge J.hodge
    (f.linear.baseChange ℂ) (g.linear.baseChange ℂ) f.preserves_hodge g.preserves_hodge
    (Module.Flat.lTensor_exact ℂ he) f.strict_hodge_step g.strict_hodge_step p

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
