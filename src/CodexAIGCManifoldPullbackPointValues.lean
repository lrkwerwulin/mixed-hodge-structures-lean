import CodexAIGCManifoldExteriorDerivativeLaws

/-! Pointwise pullback of actual tangent-space alternating forms.
The derivative is the manifold derivative of the original map. -/
noncomputable section
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N]

def pullbackValues {n : ℕ} (f : M → N) (α : SmoothForm (M := N) J n) :
    ∀ x : M, FormFiber I n x :=
  fun x => (α (f x)).compContinuousLinearMap (mfderiv I J f x)

omit [IsManifold I ∞ M] in
theorem pullbackValues_apply {n : ℕ} (f : M → N)
    (α : SmoothForm (M := N) J n) (x : M) (v : Fin n → TangentSpace I x) :
    pullbackValues I J f α x v = α (f x) (fun i => mfderiv I J f x (v i)) := rfl

omit [IsManifold I ∞ M] in
theorem pullbackValues_add {n : ℕ} (f : M → N)
    (α β : SmoothForm (M := N) J n) :
    pullbackValues I J f (α + β) =
      fun x => pullbackValues I J f α x + pullbackValues I J f β x := by
  funext x
  ext v
  rfl

omit [IsManifold I ∞ M] in
theorem pullbackValues_smul {n : ℕ} (f : M → N)
    (c : ℝ) (α : SmoothForm (M := N) J n) :
    pullbackValues I J f (c • α) = fun x => c • pullbackValues I J f α x := by
  funext x
  ext v
  rfl

omit [IsManifold I ∞ M] in
theorem pullbackValues_zero (n : ℕ) (f : M → N) :
    pullbackValues I J f (0 : SmoothForm (M := N) J n) = fun _ => 0 := by
  funext x
  ext v
  rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
