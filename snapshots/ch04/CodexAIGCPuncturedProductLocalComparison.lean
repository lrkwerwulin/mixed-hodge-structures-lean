import CodexAIGCPuncturedPolydiskTranslatedComparison
import CodexAIGCClosedZeroFormConstant

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped ContDiff

namespace CodexAIGC.PuncturedProductLocalComparison

open CoordinateDivisionCoefficients (E)

variable {d : ℕ}

def domain (K : Finset (Fin d)) (c : E d) (r : ℝ) : Set (E d) :=
  univ.pi (fun i => if i ∈ K then ball (c i) r \ {0} else ball (c i) r)

theorem isOpen_domain (K : Finset (Fin d)) (c : E d) (r : ℝ) :
    IsOpen (domain K c r) := by
  apply isOpen_set_pi finite_univ
  intro i _
  by_cases hi : i ∈ K
  · rw [if_pos hi]
    exact isOpen_ball.sdiff isClosed_singleton
  · rw [if_neg hi]
    exact isOpen_ball

theorem preconnected (K : Finset (Fin d)) (c : E d) (hc : ∀ i ∈ K, c i = 0)
    {r : ℝ} (hr : 0 < r) : IsPreconnected (domain K c r) := by
  cases d with
  | zero =>
    exact (show (domain K c r).Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _).isPreconnected
  | succ d =>
    let W := PuncturedPolydiskAxisFill.domain (fun _ => ball (0 : ℂ) r) r K
    have hW : IsPreconnected W := ClosedZeroFormConstant.punctured_preconnected K (fun _ _ => rfl) hr
    have he : (fun v : E (d+1) => v+c) '' W = domain K c r := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact (PuncturedPolydiskRecenter.translated_iff K c hc r w).mpr hw
      · intro hz
        refine ⟨z-c, (PuncturedPolydiskRecenter.translated_iff K c hc r (z-c)).mp ?_, sub_add_cancel _ _⟩
        rwa [sub_add_cancel]
    rw [← he]
    exact hW.image _ (continuous_id.add continuous_const).continuousOn

private theorem zero_positive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {V F : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Subsingleton V]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℕ}
    (a : V [⋀^Fin (p+1)]→L[𝕜] F) : a = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact a.map_coord_zero (0 : Fin (p+1)) (Subsingleton.elim _ _)

private theorem exterior_zero {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {V F : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (p : ℕ) :
    extDeriv (0 : V → V [⋀^Fin p]→L[𝕜] F) = 0 := by
  funext v
  rw [extDeriv, fderiv_zero]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 V F).map_zero

theorem exists_holomorphic {p : ℕ} (K : Finset (Fin d)) (c : E d)
    (hc : ∀ i ∈ K, c i = 0) {r : ℝ} (hr : 0 < r)
    (a : E d → E d [⋀^Fin (p+1)]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ a (domain K c r)) (hd : EqOn (extDeriv a) 0 (domain K c r)) :
    ∃ (b : E d → E d [⋀^Fin (p+1)]→L[ℂ] ℂ) (η : E d → E d [⋀^Fin p]→L[ℝ] ℂ),
      AnalyticOnNhd ℂ b (domain K c r) ∧ EqOn (extDeriv b) 0 (domain K c r) ∧
      ContDiffOn ℝ ∞ η (domain K c r) ∧
      EqOn (extDeriv η) (fun z => a z - (b z).restrictScalars ℝ) (domain K c r) := by
  cases d with
  | zero =>
    refine ⟨0,0,analyticOnNhd_const,?_,contDiffOn_const,?_⟩
    · rw [exterior_zero]
      exact fun _ _ => rfl
    · rw [exterior_zero]
      intro z hz
      change 0 = a z - ((0 : E 0 [⋀^Fin (p+1)]→L[ℂ] ℂ).restrictScalars ℝ)
      rw [zero_positive (a z)]
      ext v
      simp
  | succ d =>
    exact PuncturedPolydiskTranslatedComparison.exists_holomorphic K c hc hr a ha hd

theorem holomorphic_of_smooth {p : ℕ} (K : Finset (Fin d)) (c : E d)
    (hc : ∀ i ∈ K, c i = 0) {r : ℝ} (hr : 0 < r)
    (a : E d → E d [⋀^Fin (p+1)]→L[ℂ] ℂ)
    (ha : AnalyticOnNhd ℂ a (domain K c r)) (hd : EqOn (extDeriv a) 0 (domain K c r))
    (η : E d → E d [⋀^Fin p]→L[ℝ] ℂ)
    (hη : ContDiffOn ℝ ∞ η (domain K c r))
    (he : ∀ z ∈ domain K c r, extDeriv η z = (a z).restrictScalars ℝ) :
    ∃ b : E d → E d [⋀^Fin p]→L[ℂ] ℂ,
      AnalyticOnNhd ℂ b (domain K c r) ∧ EqOn (extDeriv b) a (domain K c r) := by
  cases d with
  | zero =>
    refine ⟨0,analyticOnNhd_const,?_⟩
    rw [exterior_zero]
    exact fun z _ => (zero_positive (a z)).symm
  | succ d =>
    exact PuncturedPolydiskTranslatedComparison.holomorphic_of_smooth K c hc hr a ha hd η
      (fun z hz => (hη.contDiffAt ((isOpen_domain K c r).mem_nhds hz)).of_le (by simp)) he

#print axioms preconnected
#print axioms exists_holomorphic
#print axioms holomorphic_of_smooth

end CodexAIGC.PuncturedProductLocalComparison
