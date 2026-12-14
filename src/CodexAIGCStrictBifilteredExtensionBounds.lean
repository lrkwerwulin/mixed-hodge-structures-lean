import CodexAIGCStrictExtensionFiltrationBounds

/-! Simultaneous strictness implies bounds without first assuming bounds on
either middle filtration. The common top intersection breaks the apparent
circular dependence between the two filtrations. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open CodexAIGC.FilteredLinearMap
variable {K V U T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T]

theorem strict_bifiltered_extension_bounded
    (f : V →ₗ[K] U) (g : U →ₗ[K] T) (he : Function.Exact f g)
    (L : IncreasingFiltration K V) (R : IncreasingFiltration K T)
    (LF : DecreasingFiltration K V) (RF : DecreasingFiltration K T)
    (W F : ℤ → Submodule K U)
    (hf : ∀ p n, Strict f (LF.step p ⊓ L.step n) (F p ⊓ W n))
    (hg : ∀ p n, Strict g (F p ⊓ W n) (RF.step p ⊓ R.step n)) :
    (∃ a b : ℤ, W a = ⊥ ∧ W b = ⊤) ∧
    (∃ a b : ℤ, F a = ⊤ ∧ F b = ⊥) := by
  obtain ⟨a,b,_,hb⟩ := L.bounded
  obtain ⟨c,d,_,hd⟩ := R.bounded
  obtain ⟨p,q,hp,_⟩ := LF.bounded
  obtain ⟨r,s,hr,_⟩ := RF.bounded
  have hL : L.step (max b d) = ⊤ :=
    top_unique (hb ▸ L.monotone (le_max_left b d))
  have hR : R.step (max b d) = ⊤ :=
    top_unique (hd ▸ R.monotone (le_max_right b d))
  have hLF : LF.step (min p r) = ⊤ :=
    top_unique (hp ▸ LF.antitone (min_le_left p r))
  have hRF : RF.step (min p r) = ⊤ :=
    top_unique (hr ▸ RF.antitone (min_le_right p r))
  have hBoth : F (min p r) ⊓ W (max b d) = ⊤ :=
    strict_extension_step_top f g he _ _ _ (hf _ _) (hg _ _)
      (by rw [hLF,hL,inf_top_eq]) (by rw [hRF,hR,inf_top_eq])
  have hF : F (min p r) = ⊤ := top_unique (hBoth ▸ inf_le_left)
  have hW : W (max b d) = ⊤ := top_unique (hBoth ▸ inf_le_right)
  have hfW : ∀ n, Strict f (L.step n) (W n) := by
    intro n
    simpa only [hLF,hF,top_inf_eq] using hf (min p r) n
  have hgW : ∀ n, Strict g (W n) (R.step n) := by
    intro n
    simpa only [hF,hRF,top_inf_eq] using hg (min p r) n
  have hfF : ∀ i, Strict f (LF.step i) (F i) := by
    intro i
    simpa only [hL,hW,inf_top_eq] using hf i (max b d)
  have hgF : ∀ i, Strict g (F i) (RF.step i) := by
    intro i
    simpa only [hW,hR,inf_top_eq] using hg i (max b d)
  exact ⟨strict_increasing_extension_bounded f g he L R W hfW hgW,
    strict_decreasing_extension_bounded f g he LF RF F hfF hgF⟩

end CodexAIGC.MixedHodge
