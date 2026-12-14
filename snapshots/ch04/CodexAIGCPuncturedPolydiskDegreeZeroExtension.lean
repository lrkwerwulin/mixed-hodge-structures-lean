import CodexAIGCPuncturedCoordinateEulerExtension
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerDegreeZero

open CoordinateDivisionCoefficients PuncturedDiscDescent AnalyticDirectionalDerivative

variable {d : ℕ}

private def axes (A : Fin (d+1) → Set ℂ) (r : ℝ)
    (K : Finset (Fin (d+1))) (j : Fin (d+1)) : Set ℂ :=
  if j ∈ K then puncturedDisc r else A j

private theorem punctured_eq (r : ℝ) :
    puncturedDisc r = ball (0 : ℂ) r ∩ ({0} : Set ℂ)ᶜ := by
  ext z
  simp only [puncturedDisc, mem_setOf_eq, mem_inter_iff, mem_ball, dist_zero_right,
    mem_compl_iff, mem_singleton_iff]
  exact and_comm

private theorem punctured_open (r : ℝ) : IsOpen (puncturedDisc r) := by
  rw [punctured_eq]
  exact isOpen_ball.inter isClosed_singleton.isOpen_compl

private theorem product_subset {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {K : Finset (Fin (d+1))} (hK : ∀ j ∈ K, A j = ball (0 : ℂ) r) :
    univ.pi (axes A r K) ⊆ univ.pi A := by
  intro z hz j hj
  have h := hz j hj
  by_cases hmem : j ∈ K
  · rw [axes, if_pos hmem, punctured_eq] at h
    rw [hK j hmem]
    exact h.1
  · simpa only [axes, if_neg hmem] using h

private theorem insert_domain {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {K : Finset (Fin (d+1))} {i : Fin (d+1)} (hi : i ∉ K)
    (hAi : A i = ball (0 : ℂ) r) :
    Function.update (axes A r (insert i K)) i (ball (0 : ℂ) r) = axes A r K := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, axes, if_neg hi, hAi]
  · rw [Function.update_of_ne hj]
    simp only [axes, Finset.mem_insert, hj, false_or]

private theorem insert_subset_and_dense {A : Fin (d+1) → Set ℂ} {r : ℝ}
    {K : Finset (Fin (d+1))} {i : Fin (d+1)} (hi : i ∉ K)
    (hAi : A i = ball (0 : ℂ) r) :
    univ.pi (axes A r (insert i K)) ⊆ univ.pi (axes A r K) ∧
      univ.pi (axes A r K) ⊆ closure (univ.pi (axes A r (insert i K))) := by
  constructor
  · intro z hz j hj
    have he := hz j hj
    by_cases hji : j = i
    · subst j
      rw [axes, if_pos (Finset.mem_insert_self _ _), punctured_eq] at he
      rw [axes, if_neg hi, hAi]
      exact he.1
    · simpa only [axes,Finset.mem_insert, hji, false_or] using he
  · rw [closure_pi_set]
    intro z hz j hj
    change z j ∈ closure (axes A r (insert i K) j)
    have he := hz j hj
    by_cases hji : j = i
    · subst j
      rw [axes, if_neg hi, hAi] at he
      rw [axes, if_pos (Finset.mem_insert_self _ _), punctured_eq]
      exact (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter isOpen_ball he
    · apply subset_closure
      simpa only [axes,Finset.mem_insert, hji, false_or] using he

private def normalDerivative (i : Fin (d+1)) (f : E (d+1) → ℂ) (z : E (d+1)) : ℂ :=
  z i * fderiv ℂ f z (normal i)

private theorem normalDerivative_continuousOn {U : Set (E (d+1))} {f : E (d+1) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin (d+1)) :
    ContinuousOn (normalDerivative i f) U := by
  intro z hz
  have hp : ContinuousAt (fun x : E (d+1) => x i) z :=
    (ContinuousLinearMap.proj i : E (d+1) →L[ℂ] ℂ).continuous.continuousAt
  have hd := (AnalyticDirectionalDerivative.analyticAt (hf z hz) (normal i)).continuousAt
  exact (hp.mul hd).continuousWithinAt

private theorem normalDerivative_congr {U : Set (E (d+1))} {f g : E (d+1) → ℂ}
    (hU : IsOpen U) (h : EqOn f g U) (i : Fin (d+1)) :
    EqOn (normalDerivative i f) (normalDerivative i g) U := by
  intro z hz
  have he : f =ᶠ[𝓝 z] g := (hU.eventually_mem hz).mono (fun _ hw => h hw)
  have hd : fderiv ℂ f z = fderiv ℂ g z := he.fderiv_eq
  change z i * fderiv ℂ f z (normal i) = z i * fderiv ℂ g z (normal i)
  rw [hd]

set_option maxHeartbeats 800000 in
/-- A holomorphic function on a punctured coordinate product extends to
the full product if its Euler derivatives in all missing directions extend. -/
theorem extends_across_all_coordinates (A : Fin (d+1) → Set ℂ) (hA : ∀ j, IsOpen (A j))
    {r : ℝ} (hr : 0 < r) {z₀ : ℂ} (hz₀ : z₀ ∈ puncturedDisc r)
    (K : Finset (Fin (d+1))) (hK : ∀ j ∈ K, A j = ball (0 : ℂ) r)
    {f : E (d+1) → ℂ} (hf : AnalyticOnNhd ℂ f (univ.pi (axes A r K)))
    (hD : ∀ j ∈ K, ∃ G : E (d+1) → ℂ, AnalyticOnNhd ℂ G (univ.pi A) ∧
      EqOn (normalDerivative j f) G (univ.pi (axes A r K))) :
    ∃ F : E (d+1) → ℂ, AnalyticOnNhd ℂ F (univ.pi A) ∧
      EqOn f F (univ.pi (axes A r K)) := by
  classical
  induction K using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f,?_,fun _ _ => rfl⟩
    have hE : axes A r (∅ : Finset (Fin (d+1))) = A :=
      funext (fun j => if_neg (Finset.notMem_empty j))
    rwa [hE] at hf
  | @insert i K hi ih =>
    have hAi := hK i (Finset.mem_insert_self _ _)
    have hK' (j : Fin (d+1)) (hj : j ∈ K) := hK j (Finset.mem_insert_of_mem hj)
    have hAx (j : Fin (d+1)) : IsOpen (axes A r (insert i K) j) := by
      by_cases hj : j ∈ insert i K
      · rw [axes, if_pos hj]
        exact punctured_open r
      · rw [axes, if_neg hj]
        exact hA j
    have hU : IsOpen (univ.pi (axes A r (insert i K))) :=
      isOpen_set_pi finite_univ (fun j _ => hAx j)
    obtain ⟨G,hG,he⟩ := hD i (Finset.mem_insert_self _ _)
    have hfilled := insert_domain hi hAi (r := r)
    have hG' : AnalyticOnNhd ℂ G
        (univ.pi (Function.update (axes A r (insert i K)) i (ball (0 : ℂ) r))) := by
      rw [hfilled]
      exact hG.mono (product_subset hK')
    obtain ⟨b,hb,heqb⟩ := extends_on_coordinate_product i (axes A r (insert i K))
      hAx hr (if_pos (Finset.mem_insert_self _ _)) hz₀ hf hG' he
    rw [hfilled] at hb
    obtain ⟨hsub,hdense⟩ := insert_subset_and_dense (r := r) hi hAi
    have hDb (j : Fin (d+1)) (hj : j ∈ K) :
        ∃ G : E (d+1) → ℂ, AnalyticOnNhd ℂ G (univ.pi A) ∧
          EqOn (normalDerivative j b) G (univ.pi (axes A r K)) := by
      obtain ⟨H,hH,heH⟩ := hD j (Finset.mem_insert_of_mem hj)
      refine ⟨H,hH,?_⟩
      have he₀ := (normalDerivative_congr hU heqb j).symm.trans heH
      exact he₀.of_subset_closure (normalDerivative_continuousOn hb j)
        ((hH.mono (product_subset hK')).continuousOn) hsub hdense
    obtain ⟨F,hF,heF⟩ := ih hK' hb hDb
    exact ⟨F,hF,heqb.trans (heF.mono hsub)⟩

#print axioms extends_across_all_coordinates

/-- The scalar extension in a polydisk centered at the original chart point.
The punctured axes are precisely the selected coordinates vanishing there. -/
theorem extends_polydisk {n : ℕ} (c : E n) (K : Finset (Fin n)) (hc : ∀ i ∈ K, c i = 0)
    {r : ℝ} (hr : 0 < r) {f : E n → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0}))
    (hD : ∀ i ∈ K, ∃ G : E n → ℂ, AnalyticOnNhd ℂ G (ball c r) ∧
      EqOn (fun z => z i * fderiv ℂ f z (normal i)) G (ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0})) :
    ∃ F : E n → ℂ, AnalyticOnNhd ℂ F (ball c r) ∧
      EqOn f F (ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0}) := by
  cases n with
  | zero =>
    have he : {z : E 0 | ∀ i ∈ K, z i ≠ 0} = univ :=
      eq_univ_of_forall (fun _ i => Fin.elim0 i)
    refine ⟨f,?_,fun _ _ => rfl⟩
    rwa [he, inter_univ] at hf
  | succ d =>
    let A (j : Fin (d+1)) := ball (c j) r
    have hA (j : Fin (d+1)) : IsOpen (A j) := isOpen_ball
    have hAi (j : Fin (d+1)) (hj : j ∈ K) : A j = ball (0 : ℂ) r := by
      change ball (c j) r = ball (0 : ℂ) r
      rw [hc j hj]
    have hb : ball c r = univ.pi A := ball_pi _ hr
    have hU : ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0} = univ.pi (axes A r K) := by
      rw [hb]
      ext z
      constructor
      · rintro ⟨hball,hn⟩ j hj
        by_cases hmem : j ∈ K
        · rw [axes, if_pos hmem, punctured_eq]
          exact ⟨(hAi j hmem) ▸ hball j hj, hn j hmem⟩
        · rw [axes, if_neg hmem]
          exact hball j hj
      · intro hz
        refine ⟨product_subset hAi hz, fun j hmem => ?_⟩
        have hj := hz j (mem_univ j)
        rw [axes, if_pos hmem] at hj
        exact hj.1
    let z₀ : ℂ := (r/2 : ℝ)
    have hz₀ : z₀ ∈ puncturedDisc r := by
      refine ⟨Complex.ofReal_ne_zero.mpr (by linarith),?_⟩
      change ‖((r/2 : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    rw [hU,hb] at hD ⊢
    rw [hU] at hf
    exact extends_across_all_coordinates A hA hr hz₀ K hAi hf hD

#print axioms extends_polydisk

end CodexAIGC.PuncturedDiscEulerDegreeZero
