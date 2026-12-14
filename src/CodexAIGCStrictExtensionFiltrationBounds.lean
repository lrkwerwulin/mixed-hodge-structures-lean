import CodexAIGCExtensionCriterion
import Mathlib.RingTheory.Noetherian.Basic

/-! Bounds of the middle filtration are consequences of a strict extension,
not additional assumptions on the middle filtered vector space.
Prepared source; compilation is required. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open CodexAIGC.FilteredLinearMap
variable {K V U T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T]

theorem strict_extension_step_bot (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (L : Submodule K V) (P : Submodule K U)
    (R : Submodule K T) (hf : Strict f L P) (hg : Strict g P R)
    (hL : L = ⊥) (hR : R = ⊥) : P = ⊥ := by
  apply bot_unique
  intro x hx
  have hgx : g x = 0 := by
    have h := hg.preserves hx
    rw [hR] at h
    exact h
  have hxrange : x ∈ LinearMap.range f := by
    rw [← (LinearMap.exact_iff.mp he)]
    exact hgx
  obtain ⟨v,hv,hfv⟩ := hf.lift hxrange hx
  rw [hL] at hv
  have hvzero : v = 0 := hv
  change x = 0
  rw [← hfv,hvzero,map_zero]

theorem strict_extension_step_top (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (L : Submodule K V) (P : Submodule K U)
    (R : Submodule K T) (hf : Strict f L P) (hg : Strict g P R)
    (hL : L = ⊤) (hR : R = ⊤) : P = ⊤ := by
  apply top_unique
  intro x _
  have hgx : g x ∈ R := by rw [hR]; trivial
  obtain ⟨u,hu,hgu⟩ := hg.lift (show g x ∈ LinearMap.range g from ⟨x,rfl⟩) hgx
  have hker : x-u ∈ LinearMap.ker g := by
    change g (x-u) = 0
    rw [map_sub,hgu,sub_self]
  have hrange : x-u ∈ LinearMap.range f := by
    rw [← (LinearMap.exact_iff.mp he)]
    exact hker
  obtain ⟨v,hv⟩ := hrange
  have hvP : f v ∈ P := hf.preserves (by rw [hL]; trivial)
  have hx : x = f v + u := by rw [hv]; abel
  rw [hx]
  exact P.add_mem hvP hu

theorem strict_increasing_extension_bounded (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (L : IncreasingFiltration K V)
    (R : IncreasingFiltration K T) (P : ℤ → Submodule K U)
    (hf : ∀ n, Strict f (L.step n) (P n))
    (hg : ∀ n, Strict g (P n) (R.step n)) :
    ∃ a b : ℤ, P a = ⊥ ∧ P b = ⊤ := by
  obtain ⟨a,b,ha,hb⟩ := L.bounded
  obtain ⟨c,d,hc,hd⟩ := R.bounded
  have hLa : L.step (min a c) = ⊥ :=
    eq_bot_iff.mpr ((L.monotone (min_le_left a c)).trans_eq ha)
  have hRa : R.step (min a c) = ⊥ :=
    eq_bot_iff.mpr ((R.monotone (min_le_right a c)).trans_eq hc)
  have hLb : L.step (max b d) = ⊤ :=
    top_unique (hb ▸ L.monotone (le_max_left b d))
  have hRb : R.step (max b d) = ⊤ :=
    top_unique (hd ▸ R.monotone (le_max_right b d))
  exact ⟨min a c,max b d,
    strict_extension_step_bot f g he _ _ _ (hf _) (hg _) hLa hRa,
    strict_extension_step_top f g he _ _ _ (hf _) (hg _) hLb hRb⟩

theorem strict_decreasing_extension_bounded (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (L : DecreasingFiltration K V)
    (R : DecreasingFiltration K T) (P : ℤ → Submodule K U)
    (hf : ∀ p, Strict f (L.step p) (P p))
    (hg : ∀ p, Strict g (P p) (R.step p)) :
    ∃ a b : ℤ, P a = ⊤ ∧ P b = ⊥ := by
  obtain ⟨a,b,ha,hb⟩ := L.bounded
  obtain ⟨c,d,hc,hd⟩ := R.bounded
  have hLa : L.step (min a c) = ⊤ :=
    top_unique (ha ▸ L.antitone (min_le_left a c))
  have hRa : R.step (min a c) = ⊤ :=
    top_unique (hc ▸ R.antitone (min_le_right a c))
  have hLb : L.step (max b d) = ⊥ :=
    eq_bot_iff.mpr ((L.antitone (le_max_left b d)).trans_eq hb)
  have hRb : R.step (max b d) = ⊥ :=
    eq_bot_iff.mpr ((R.antitone (le_max_right b d)).trans_eq hd)
  exact ⟨min a c,max b d,
    strict_extension_step_top f g he _ _ _ (hf _) (hg _) hLa hRa,
    strict_extension_step_bot f g he _ _ _ (hf _) (hg _) hLb hRb⟩

@[reducible] def exactMiddleFinite [FiniteDimensional K V] [FiniteDimensional K T]
    (f : V →ₗ[K] U) (g : U →ₗ[K] T) (he : Function.Exact f g) :
    FiniteDimensional K U := by
  letI : IsNoetherian K U :=
    isNoetherian_of_range_eq_ker f g (LinearMap.exact_iff.mp he).symm
  infer_instance
end CodexAIGC.MixedHodge
