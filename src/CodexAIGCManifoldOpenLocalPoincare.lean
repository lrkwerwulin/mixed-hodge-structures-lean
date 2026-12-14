import CodexAIGCManifoldLocalPoincare
import CodexAIGCManifoldNestedOpenForms

/-! Native forms on an arbitrary ambient open admit positive-degree local
primitives. Chart-ball Poincare is applied to the genuine open manifold;
the resulting nested open is identified with an ambient open by actual
smooth maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

theorem manifoldOpenClosedForm_locally_exact (U : Opens M) (x : M) (hx : x ∈ U)
    (n : ℕ) (α : SmoothForm (M := U) I (n+1))
    (hclosed : exteriorDerivative I α = 0) :
    ∃ (V : Opens M) (_hxV : x ∈ V) (hVU : V ≤ U)
      (β : SmoothForm (M := V) I n),
      exteriorDerivative I β = openFormRestriction I hVU (n+1) α := by
  obtain ⟨W,hxW,β,hβ⟩ := manifoldClosedForm_locally_exact (M := U) I ⟨x,hx⟩ n α hclosed
  let V := nestedAmbientOpen U W
  have hxV : x ∈ V := ⟨⟨x,hx⟩,hxW,rfl⟩
  refine ⟨V,hxV,nestedAmbientOpen_le U W,nestedOpenFormEquiv I U W n β,?_⟩
  rw [nestedOpenFormEquiv_d,hβ,nestedOpenFormEquiv_restriction]

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

