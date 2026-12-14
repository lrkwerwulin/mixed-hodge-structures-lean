import CodexAIGCPetersSteenbrinkCh03Sec01Statements
import CodexAIGCCanonicalRationalization

/-! Criterion 3.10 on a short exact sequence of the original
coefficient modules, with the three strictness tests after rationalization. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R

variable {A B C : Type*}
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module.Finite R C]

/-- The two maps of the field criterion are the actual scalar
extensions of the two maps in the original exact sequence. -/
theorem criterion_3_10_realSubring
    (A₀ : CanonicalRationalization.MixedHodgeStructure R A)
    (C₀ : CanonicalRationalization.MixedHodgeStructure R C)
    (W : IncreasingFiltration L (L ⊗[R] B))
    (F : DecreasingFiltration ℂ (ℂ ⊗[L] (L ⊗[R] B)))
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hex : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfw : ∀ n : ℤ, (A₀.fieldHodge.weight.step n).map (f.baseChange L) ≤ W.step n)
    (hgw : ∀ n : ℤ, (W.step n).map (g.baseChange L) ≤ C₀.fieldHodge.weight.step n)
    (hff : A₀.fieldHodge.hodge.Preserves F ((f.baseChange L).baseChange ℂ))
    (hgf : F.Preserves C₀.fieldHodge.hodge ((g.baseChange L).baseChange ℂ)) :
    ∃ D : Criterion310Data L (L ⊗[R] A) (L ⊗[R] B) (L ⊗[R] C),
      D.left = A₀.fieldHodge ∧ D.right = C₀.fieldHodge ∧
      D.middleWeight = W ∧ D.middleHodge = F ∧ D.f = f.baseChange L ∧ D.g = g.baseChange L ∧
      (D.MiddleIsMixed ↔ D.BothStrict) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
