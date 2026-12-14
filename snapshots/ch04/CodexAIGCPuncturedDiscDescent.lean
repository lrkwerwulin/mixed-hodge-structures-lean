import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscDescent

def halfPlane (r : ℝ) : Set ℂ := {w | w.re < Real.log r}

def puncturedDisc (r : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < r}

private theorem isOpen_puncturedDisc (r : ℝ) : IsOpen (puncturedDisc r) := by
  change IsOpen ({0}ᶜ ∩ {z : ℂ | ‖z‖ < r})
  exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)

theorem exp_mem {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ halfPlane r) :
    Complex.exp w ∈ puncturedDisc r := by
  change w.re < Real.log r at hw
  refine ⟨Complex.exp_ne_zero w, ?_⟩
  rw [Complex.norm_exp, ← Real.exp_log hr, Real.exp_lt_exp]
  exact hw

theorem log_mem {r : ℝ} {z : ℂ} (hz : z ∈ puncturedDisc r) :
    Complex.log z ∈ halfPlane r := by
  change (Complex.log z).re < Real.log r
  rw [Complex.log_re]
  exact Real.log_lt_log (norm_pos_iff.mpr hz.1) hz.2

private theorem localLog {z : ℂ} (hz : z ≠ 0) :
    ∃ l : ℂ → ℂ, l z = Complex.log z ∧ AnalyticAt ℂ l z ∧
      ∀ᶠ a in 𝓝 z, Complex.exp (l a) = a := by
  let l (a : ℂ) := Complex.log (a / z) + Complex.log z
  refine ⟨l, ?_, ?_, ?_⟩
  · simp [l, hz]
  · have hr : AnalyticAt ℂ (fun a : ℂ => a / z) z := analyticAt_id.div_const
    have hs : z / z ∈ Complex.slitPlane := by simp [hz]
    exact (hr.clog hs).add analyticAt_const
  · have hcont : ContinuousAt (fun a : ℂ => a / z) z :=
      continuousAt_id.div_const z
    have ha : ∀ᶠ a in 𝓝 z, a / z ∈ Complex.slitPlane :=
      hcont.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
    filter_upwards [ha] with a ha
    change Complex.exp (Complex.log (a / z) + Complex.log z) = a
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero ha), Complex.exp_log hz,
      div_mul_cancel₀ _ hz]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def descend (g : E × ℂ → F) (a : E × ℂ) : F := g (a.1, Complex.log a.2)

/-- A holomorphic function on a product with the covering half-plane descends
to the punctured disk when it is invariant under the periods of the exponential. -/
theorem analyticOnNhd {r : ℝ} {P : Set E} (hP : IsOpen P)
    {g : E × ℂ → F} (hg : AnalyticOnNhd ℂ g (P ×ˢ halfPlane r))
    (period : ∀ p ∈ P, ∀ w ∈ halfPlane r, ∀ n : ℤ,
      g (p, w + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = g (p, w)) :
    AnalyticOnNhd ℂ (descend g) (P ×ˢ puncturedDisc r) := by
  have fibre {p : E} (hp : p ∈ P) {u v : ℂ} (hv : v ∈ halfPlane r)
      (he : Complex.exp u = Complex.exp v) : g (p, u) = g (p, v) := by
    obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    exact period p hp v hv n
  rintro ⟨p, z⟩ hpz
  change p ∈ P ∧ z ∈ puncturedDisc r at hpz
  obtain ⟨l, hl, hana, hexp⟩ := localLog hpz.2.1
  let lift (a : E × ℂ) : E × ℂ := (a.1, l a.2)
  have hlift : AnalyticAt ℂ lift (p, z) :=
    analyticAt_fst.prod (hana.comp analyticAt_snd)
  have hlmem : lift (p, z) ∈ P ×ˢ halfPlane r := by
    change p ∈ P ∧ l z ∈ halfPlane r
    exact ⟨hpz.1, by rw [hl]; exact log_mem hpz.2⟩
  apply ((hg _ hlmem).comp hlift).congr
  have hnear : ∀ᶠ a in 𝓝 (p, z), a ∈ P ×ˢ puncturedDisc r :=
    (hP.prod (isOpen_puncturedDisc r)).mem_nhds hpz
  have hsnd : Tendsto (Prod.snd : E × ℂ → ℂ) (𝓝 (p, z)) (𝓝 z) := continuousAt_snd
  have hlnear : ∀ᶠ a : E × ℂ in 𝓝 (p, z), Complex.exp (l a.2) = a.2 := hsnd.eventually hexp
  filter_upwards [hnear, hlnear] with a ha he
  exact fibre ha.1 (log_mem ha.2) (he.trans (Complex.exp_log ha.2.1).symm)

#print axioms exp_mem
#print axioms log_mem
#print axioms analyticOnNhd

end CodexAIGC.PuncturedDiscDescent
