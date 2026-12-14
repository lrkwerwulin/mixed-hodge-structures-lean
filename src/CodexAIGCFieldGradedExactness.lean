import CodexAIGCFieldMixedSubquotients
import CodexAIGCGradedExactness
noncomputable section
namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_complexification_exact {V U T : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup T] [Module K T] (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) :
    Function.Exact (f.baseChange ℂ) (g.baseChange ℂ) := by
  simpa only [LinearMap.baseChange_eq_ltensor] using Module.Flat.lTensor_exact ℂ he

namespace FieldPureHodgeMorphism

variable {V U T : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  {k : ℤ} {H : FieldPureHodgeStructure K V k} {H' : FieldPureHodgeStructure K U k}
  {H'' : FieldPureHodgeStructure K T k}

def hodgeGradedLinear (f : FieldPureHodgeMorphism H H') (p : ℤ) :
    H.hodge.Graded p →ₗ[ℂ] H'.hodge.Graded p :=
  H.hodge.gradedLinear H'.hodge (f.linear.baseChange ℂ) f.preserves p

theorem hodgeGradedLinear_exact (f : FieldPureHodgeMorphism H H')
    (g : FieldPureHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear) (p : ℤ) :
    Function.Exact (f.hodgeGradedLinear p) (g.hodgeGradedLinear p) :=
  DecreasingFiltration.gradedLinear_exact H.hodge H'.hodge H''.hodge
    (f.linear.baseChange ℂ) (g.linear.baseChange ℂ) f.preserves g.preserves
    (field_complexification_exact f.linear g.linear he) f.strict_hodge_step g.strict_hodge_step p

end FieldPureHodgeMorphism

namespace FieldMixedHodgeMorphism

variable {V U T : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K U}
  {H'' : FieldMixedHodgeStructure K T}

/-- The weight graded maps of an exact pair of mixed Hodge morphisms are exact. -/
theorem gradedLinear_exact (f : FieldMixedHodgeMorphism H H') (g : FieldMixedHodgeMorphism H' H'')
    (he : Function.Exact f.linear g.linear) (n : ℤ) :
    Function.Exact (f.gradedLinear n) (g.gradedLinear n) :=
  gradedMap_exact f.linear g.linear he
    (H.weight.step n) (H.weight.step (n - 1))
    (H'.weight.step n) (H'.weight.step (n - 1))
    (H''.weight.step n) (H''.weight.step (n - 1)) (H'.weight.predecessor_le n)
    (fun x hx => f.weight_preserves n ⟨x, hx, rfl⟩)
    (fun x hx => f.weight_preserves (n - 1) ⟨x, hx, rfl⟩)
    (fun x hx => g.weight_preserves n ⟨x, hx, rfl⟩)
    (fun x hx => g.weight_preserves (n - 1) ⟨x, hx, rfl⟩)
    (f.strict_weight_step n) (g.strict_weight_step (n - 1))

def hodgeGradedLinear (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
    H.hodge.Graded p →ₗ[ℂ] H'.hodge.Graded p :=
  H.hodge.gradedLinear H'.hodge (f.linear.baseChange ℂ) f.hodge_preserves p

/-- The Hodge graded maps of an exact pair of mixed morphisms are exact. -/
theorem hodgeGradedLinear_exact (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear) (p : ℤ) :
    Function.Exact (f.hodgeGradedLinear p) (g.hodgeGradedLinear p) :=
  DecreasingFiltration.gradedLinear_exact H.hodge H'.hodge H''.hodge
    (f.linear.baseChange ℂ) (g.linear.baseChange ℂ) f.hodge_preserves g.hodge_preserves
    (field_complexification_exact f.linear g.linear he) f.strict_hodge_step g.strict_hodge_step p

def bigradedLinear (f : FieldMixedHodgeMorphism H H') (n p : ℤ) :
    (H.gradedPure n).hodge.Graded p →ₗ[ℂ] (H'.gradedPure n).hodge.Graded p :=
  (f.gradedPureMorphism n).hodgeGradedLinear p

/-- Exactness survives first taking weight graded pieces and then Hodge graded pieces. -/
theorem bigradedLinear_exact (f : FieldMixedHodgeMorphism H H')
    (g : FieldMixedHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear) (n p : ℤ) :
    Function.Exact (f.bigradedLinear n p) (g.bigradedLinear n p) :=
  FieldPureHodgeMorphism.hodgeGradedLinear_exact (f.gradedPureMorphism n) (g.gradedPureMorphism n)
    (f.gradedLinear_exact g he n) p

end FieldMixedHodgeMorphism

end CodexAIGC.MixedHodge
