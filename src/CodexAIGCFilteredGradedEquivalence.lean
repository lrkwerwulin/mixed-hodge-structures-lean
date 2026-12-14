import CodexAIGCFilteredQuotientTransport
import CodexAIGCSpectralScalarNaturality

/-! A filtration-preserving linear equivalence induces an equivalence of
the actual associated graded quotients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {L V U : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup U] [Module L U]

theorem filteredEquiv_step_eq_comap (F : DecreasingFiltration L V)
    (G : DecreasingFiltration L U) (e : V ≃ₗ[L] U)
    (he : ∀ p, (F.step p).map e.toLinearMap = G.step p) (p : ℤ) :
    F.step p = (G.step p).comap e.toLinearMap := by
  rw [← he p, Submodule.comap_map_eq_of_injective e.injective]

def filteredGradedEquiv (F : DecreasingFiltration L V)
    (G : DecreasingFiltration L U) (e : V ≃ₗ[L] U)
    (he : ∀ p, (F.step p).map e.toLinearMap = G.step p) (p : ℤ) :
    GradedQuotient (F.step p) (F.step (p+1)) ≃ₗ[L]
      GradedQuotient (G.step p) (G.step (p+1)) :=
  (subspacePairCast _ _ _ _ (filteredEquiv_step_eq_comap F G e he p)
    (filteredEquiv_step_eq_comap F G e he (p+1))).trans
      (QuotientTransport.comapGradedEquiv (G.step p) (G.step (p+1)) e)

end CodexAIGC.MixedHodge
