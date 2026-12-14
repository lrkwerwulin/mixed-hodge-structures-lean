import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Integer indexed filtrations

Bounded increasing and decreasing filtrations. Strictness is a property to be
proved about maps, never a field in the definition of a filtered object.
-/

noncomputable section

namespace CodexAIGC.MixedHodge

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- An exhaustive and separated finite increasing filtration. -/
structure IncreasingFiltration where
  step : ℤ → Submodule K V
  monotone : Monotone step
  bounded : ∃ a b : ℤ, step a = ⊥ ∧ step b = ⊤

/-- An exhaustive and separated finite decreasing filtration. -/
structure DecreasingFiltration where
  step : ℤ → Submodule K V
  antitone : Antitone step
  bounded : ∃ a b : ℤ, step a = ⊤ ∧ step b = ⊥

variable {K V}
variable {V' : Type*} [AddCommGroup V'] [Module K V']

namespace IncreasingFiltration

theorem step_le (W : IncreasingFiltration K V) {i j : ℤ} (h : i ≤ j) :
    W.step i ≤ W.step j := W.monotone h

theorem predecessor_le (W : IncreasingFiltration K V) (n : ℤ) :
    W.step (n - 1) ≤ W.step n := W.monotone (by omega)

/-- Reverse the indices to obtain a decreasing filtration. -/
def reverse (W : IncreasingFiltration K V) : DecreasingFiltration K V where
  step n := W.step (-n)
  antitone := fun _ _ h => W.monotone (neg_le_neg h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := W.bounded
    exact ⟨-b, -a, by simpa using hb, by simpa using ha⟩

/-- Induced filtration on a subspace, with the same integer indices. -/
def restrict (W : IncreasingFiltration K V) (P : Submodule K V) :
    IncreasingFiltration K P where
  step n := (W.step n).comap P.subtype
  monotone := fun _ _ h => Submodule.comap_mono (W.monotone h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := W.bounded
    exact ⟨a, b, by simp [ha], by simp [hb]⟩

/-- A surjective map transports a bounded filtration to its target. -/
def map (W : IncreasingFiltration K V) (f : V →ₗ[K] V')
    (hf : Function.Surjective f) : IncreasingFiltration K V' where
  step n := (W.step n).map f
  monotone := fun _ _ h => Submodule.map_mono (W.monotone h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := W.bounded
    refine ⟨a, b, ?_, ?_⟩
    · simp [ha]
    · simpa [hb] using LinearMap.range_eq_top.mpr hf

/-- Quotient filtration, not a chosen splitting. -/
def quotient (W : IncreasingFiltration K V) (P : Submodule K V) :
    IncreasingFiltration K (V ⧸ P) := W.map P.mkQ P.mkQ_surjective

/-- Pullback along an injective map preserves separatedness. -/
def comap (W : IncreasingFiltration K V') (f : V →ₗ[K] V')
    (hf : Function.Injective f) : IncreasingFiltration K V where
  step n := (W.step n).comap f
  monotone := fun _ _ h => Submodule.comap_mono (W.monotone h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := W.bounded
    refine ⟨a, b, ?_, by simp [hb]⟩
    simpa [ha] using LinearMap.ker_eq_bot.mpr hf

/-- The denominator is inside `W_n`, rather than inside the ambient space. -/
def gradedDenominator (W : IncreasingFiltration K V) (n : ℤ) :
    Submodule K (W.step n) := (W.step (n - 1)).comap (W.step n).subtype

/-- The genuine associated graded piece `W_n / W_{n-1}`. -/
abbrev Graded (W : IncreasingFiltration K V) (n : ℤ) :=
  (W.step n) ⧸ W.gradedDenominator n

end IncreasingFiltration

namespace DecreasingFiltration

theorem step_le (F : DecreasingFiltration K V) {i j : ℤ} (h : i ≤ j) :
    F.step j ≤ F.step i := F.antitone h

def reverse (F : DecreasingFiltration K V) : IncreasingFiltration K V where
  step n := F.step (-n)
  monotone := fun _ _ h => F.antitone (neg_le_neg h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := F.bounded
    exact ⟨-b, -a, by simpa using hb, by simpa using ha⟩

def restrict (F : DecreasingFiltration K V) (P : Submodule K V) :
    DecreasingFiltration K P where
  step n := (F.step n).comap P.subtype
  antitone := fun _ _ h => Submodule.comap_mono (F.antitone h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := F.bounded
    exact ⟨a, b, by simp [ha], by simp [hb]⟩

def map (F : DecreasingFiltration K V) (f : V →ₗ[K] V')
    (hf : Function.Surjective f) : DecreasingFiltration K V' where
  step n := (F.step n).map f
  antitone := fun _ _ h => Submodule.map_mono (F.antitone h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := F.bounded
    refine ⟨a, b, ?_, ?_⟩
    · simpa [ha] using LinearMap.range_eq_top.mpr hf
    · simp [hb]

def quotient (F : DecreasingFiltration K V) (P : Submodule K V) :
    DecreasingFiltration K (V ⧸ P) := F.map P.mkQ P.mkQ_surjective

def comap (F : DecreasingFiltration K V') (f : V →ₗ[K] V')
    (hf : Function.Injective f) : DecreasingFiltration K V where
  step n := (F.step n).comap f
  antitone := fun _ _ h => Submodule.comap_mono (F.antitone h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := F.bounded
    refine ⟨a, b, by simp [ha], ?_⟩
    simpa [hb] using LinearMap.ker_eq_bot.mpr hf

/-- A filtration concentrated at a single Hodge index. -/
def concentrated (r : ℤ) : DecreasingFiltration K V where
  step p := if p ≤ r then ⊤ else ⊥
  antitone := by
    intro i j hij
    by_cases hj : j ≤ r
    · have hi : i ≤ r := hij.trans hj
      simp [hi, hj]
    · simp [hj]
  bounded := ⟨r, r + 1, by simp, by simp⟩

@[simp] theorem concentrated_step (r p : ℤ) :
    (concentrated (K := K) (V := V) r).step p = if p ≤ r then ⊤ else ⊥ := rfl

/-- Reindex a filtration, used for Tate twists. -/
def shift (F : DecreasingFiltration K V) (r : ℤ) : DecreasingFiltration K V where
  step p := F.step (p + r)
  antitone := fun _ _ h => F.antitone (by omega)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := F.bounded
    exact ⟨a - r, b - r, by simpa using ha, by simpa using hb⟩

/-- Filtration preservation is a morphism property; it does not assert strictness. -/
def Preserves (F : DecreasingFiltration K V) (G : DecreasingFiltration K V')
    (f : V →ₗ[K] V') : Prop := ∀ p, (F.step p).map f ≤ G.step p

theorem preserves_id (F : DecreasingFiltration K V) : F.Preserves F LinearMap.id := by
  intro p
  simp

theorem preserves_comp {V'' : Type*} [AddCommGroup V''] [Module K V'']
    (F : DecreasingFiltration K V) (G : DecreasingFiltration K V')
    (H : DecreasingFiltration K V'') (f : V →ₗ[K] V') (g : V' →ₗ[K] V'')
    (hf : F.Preserves G f) (hg : G.Preserves H g) : F.Preserves H (g.comp f) := by
  intro p
  rw [Submodule.map_comp]
  exact (Submodule.map_mono (hf p)).trans (hg p)

/-- Restriction then quotient induces the Hodge filtration on a weight piece. -/
def onGraded (F : DecreasingFiltration K V) (W : IncreasingFiltration K V)
    (n : ℤ) : DecreasingFiltration K (W.Graded n) :=
  (F.restrict (W.step n)).quotient (W.gradedDenominator n)

end DecreasingFiltration

@[simp] theorem IncreasingFiltration.reverse_reverse_step
    (W : IncreasingFiltration K V) (n : ℤ) :
    (W.reverse.reverse).step n = W.step n := by
  simp [IncreasingFiltration.reverse, DecreasingFiltration.reverse]

@[simp] theorem DecreasingFiltration.reverse_reverse_step
    (F : DecreasingFiltration K V) (n : ℤ) :
    (F.reverse.reverse).step n = F.step n := by
  simp [IncreasingFiltration.reverse, DecreasingFiltration.reverse]

end CodexAIGC.MixedHodge
