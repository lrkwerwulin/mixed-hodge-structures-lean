import CodexAIGCFiltration
import Mathlib.Data.Int.Interval

namespace CodexAIGC.MixedHodge.DecreasingFiltration
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem step_eq_of_finite_interval (F G : DecreasingFiltration K V) (a b : ℤ)
    (hFa : F.step a=⊤) (hGa : G.step a=⊤)
    (hFb : F.step b=⊥) (hGb : G.step b=⊥)
    (h : ∀ p ∈ Finset.Icc a b,F.step p=G.step p) (p : ℤ) : F.step p=G.step p := by
  by_cases ha : p<a
  · have hf : F.step p=⊤ := top_unique (by rw [← hFa];exact F.antitone (le_of_lt ha))
    have hg : G.step p=⊤ := top_unique (by rw [← hGa];exact G.antitone (le_of_lt ha))
    exact hf.trans hg.symm
  by_cases hb : b<p
  · have hf : F.step p=⊥ := bot_unique (by rw [← hFb];exact F.antitone (le_of_lt hb))
    have hg : G.step p=⊥ := bot_unique (by rw [← hGb];exact G.antitone (le_of_lt hb))
    exact hf.trans hg.symm
  exact h p (Finset.mem_Icc.mpr ⟨le_of_not_gt ha,le_of_not_gt hb⟩)

end CodexAIGC.MixedHodge.DecreasingFiltration