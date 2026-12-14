import CodexAIGCAnalyticFiniteSlices
import CodexAIGCAnalyticFiberZero
import CodexAIGCAnalyticZeroSetRegularEquation

noncomputable section
set_option autoImplicit false

open Filter Metric ContinuousLinearMap
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

section Product

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- If all nearby zeros of a scalar analytic function lie on a regular
hypersurface, they fill that hypersurface near the given zero. This
form gives its analytic parametrization over the remaining coordinates. -/
theorem exists_analytic_slice_of_regular_zero_equation
    {f g : ℂ × H → ℂ} {p : ℂ × H} {U : Set (ℂ × H)}
    (hf : AnalyticAt ℂ f p) (h0 : f p = 0) (hg : AnalyticAt ℂ g p)
    (hD : fderiv ℂ g p (1, 0) ≠ 0) (hU : U ∈ 𝓝 p)
    (hZeros : ∀ q ∈ U, f q = 0 → g q = 0) :
    ∃ a : H → ℂ × H, AnalyticAt ℂ a p.2 ∧ a p.2 = p ∧
      ∃ V : Set H, V ∈ 𝓝 p.2 ∧ Set.InjOn a V ∧
        ∀ v ∈ V, a v ∈ U ∧ f (a v) = 0 := by
  let G : ℂ × H → ℂ × H := fun q => (g q, q.2)
  have hG : AnalyticAt ℂ G p := hg.prod ((ContinuousLinearMap.snd ℂ ℂ H).analyticAt p)
  have hGDeriv : fderiv ℂ G p = (fderiv ℂ g p).prod (ContinuousLinearMap.snd ℂ ℂ H) :=
    (hg.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
  have hB : firstDerivativeBlock (fderiv ℂ G p) 1 = fderiv ℂ g p (1, 0) := by
    rw [hGDeriv]
    rfl
  obtain ⟨c, hc, hEq, hcInv, _⟩ := exists_analytic_firstCoordinateReplacement hG
    (scalarCLM_bijective_of_apply_one_ne_zero _ (hB.symm ▸ hD))
  have hFormula (q : ℂ × H) : c q = (g q, q.2) := hEq q
  have hc0 : c p = (0, p.2) := by
    rw [hFormula, hZeros p (mem_of_mem_nhds hU) h0]
  let L : H × ℂ →L[ℂ] ℂ × H := (ContinuousLinearMap.snd ℂ H ℂ).prod
    (ContinuousLinearMap.fst ℂ H ℂ)
  let ψ : H × ℂ → ℂ × H := c.symm ∘ L
  have hL0 : L (p.2, 0) = c p := hc0.symm
  have hψ0 : ψ (p.2, 0) = p :=
    (congrArg c.symm hL0).trans (c.left_inv hc)
  have hψ : AnalyticAt ℂ ψ (p.2, 0) :=
    (hL0.symm ▸ hcInv).comp (L.analyticAt (p.2, 0))
  let W := L ⁻¹' c.target ∩ ψ ⁻¹' U
  have hN : W ∈ 𝓝 (p.2, (0 : ℂ)) := by
    have htc : c.target ∈ 𝓝 (L (p.2, 0)) := hL0.symm ▸ c.open_target.mem_nhds (c.map_source hc)
    have hψU : U ∈ 𝓝 (ψ (p.2, 0)) := hψ0.symm ▸ hU
    exact inter_mem (L.continuous.continuousAt.preimage_mem_nhds htc)
      (hψ.continuousAt.preimage_mem_nhds hψU)
  obtain ⟨B, hB, D, hD, hBD⟩ := Filter.mem_prod_iff.mp
    (show W ∈ (𝓝 p.2) ×ˢ (𝓝 (0 : ℂ)) by rw [← nhds_prod_eq]; exact hN)
  obtain ⟨R, hR, hRD⟩ := nhds_basis_ball.mem_iff.mp hD
  have hBD' (v : H) (t : ℂ) (hv : v ∈ B) (ht : t ∈ ball 0 R) :
      (v, t) ∈ W := hBD ⟨hv, hRD ht⟩
  let F := f ∘ ψ
  have hF : AnalyticAt ℂ F (p.2, 0) := (hψ0.symm ▸ hf).comp hψ
  have hF0 : F (p.2, 0) = 0 := by
    change f (ψ (p.2, 0)) = 0
    rw [hψ0, h0]
  have hroot (v : H) (t : ℂ) (hv : v ∈ B) (ht : t ∈ ball 0 R) (hFt : F (v, t) = 0) :
      t = 0 := by
    have h := hBD' v t hv ht
    have hcψ : c (ψ (v, t)) = (t, v) := c.right_inv h.1
    have hfg : g (ψ (v, t)) = 0 := hZeros _ h.2 hFt
    have h' : g (ψ (v, t)) = t :=
      (congrArg Prod.fst (hFormula (ψ (v, t)))).symm.trans (congrArg Prod.fst hcψ)
    exact h'.symm.trans hfg
  have hNon : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), F (p.2, t) = 0 := by
    intro h
    letI : NeBot (𝓝[≠] (0 : ℂ)) := NormedField.nhdsNE_neBot 0
    have hm : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ∈ ball 0 R :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hR)
    obtain ⟨t, ht, hFt, ht0⟩ := (hm.and
      ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact ht0 (hroot p.2 t (mem_of_mem_nhds hB) ht hFt)
  let a : H → ℂ × H := fun v => ψ (v, 0)
  let j : H → H × ℂ := fun v => (v, 0)
  have hj : AnalyticAt ℂ j p.2 := analyticAt_id.prod analyticAt_const
  have ha : AnalyticAt ℂ a p.2 := AnalyticAt.comp (f := j) (g := ψ) (x := p.2) hψ hj
  refine ⟨a, ha, hψ0, ?_⟩
  let V := B ∩ {v | ∃ t ∈ ball (0 : ℂ) R, F (v, t) = 0}
  have hV : V ∈ 𝓝 p.2 := inter_mem hB (eventually_exists_zero_of_analytic_fiber hF hF0 hNon hR)
  have hvW (v : H) (hv : v ∈ V) : (v, 0) ∈ W := hBD' v 0 hv.1 (mem_ball_self hR)
  refine ⟨V, hV, ?_, ?_⟩
  · intro u hu v hv he
    have hCu : c (a u) = (0, u) := c.right_inv (hvW u hu).1
    have hCv : c (a v) = (0, v) := c.right_inv (hvW v hv).1
    exact congrArg Prod.snd (hCu.symm.trans ((congrArg c he).trans hCv))
  · intro v hv
    obtain ⟨t, ht, ht0⟩ := hv.2
    have he := hroot v t hv.1 ht ht0
    rw [he] at ht0
    exact ⟨(hvW v hv).2, ht0⟩

end Product

/-- A nontrivial analytic zero locus in finite-dimensional complex space
contains an analytic slice of codimension one near some zero. -/
theorem exists_analytic_slice_in_analytic_zero_set {n : ℕ}
    {f : (Fin (n+1) → ℂ) → ℂ} {U : Set (Fin (n+1) → ℂ)} {p : Fin (n+1) → ℂ}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ f U) (hp : p ∈ U) (hp0 : f p = 0)
    (hn : ¬ ∀ᶠ w in 𝓝 p, f w = 0) :
    ∃ q ∈ U, f q = 0 ∧ ∃ (b : Fin n → ℂ) (a : (Fin n → ℂ) → Fin (n+1) → ℂ),
      AnalyticAt ℂ a b ∧ a b = q ∧ ∃ V : Set (Fin n → ℂ), V ∈ 𝓝 b ∧ Set.InjOn a V ∧
        ∀ v ∈ V, a v ∈ U ∧ f (a v) = 0 := by
  obtain ⟨q, hq, hq0, g, hG, hD, hZeros⟩ :=
    exists_regular_function_vanishing_on_analytic_zero_set hF hp hp0 hn
  have hentry : ∃ i : Fin (n+1), fderiv ℂ g q (Pi.single i 1) ≠ 0 := by
    classical
    by_contra! h
    apply hD
    ext v
    have hs := pi_eq_sum_univ' v
    calc
      fderiv ℂ g q v = fderiv ℂ g q (∑ i : Fin (n+1), v i • Pi.single i (1 : ℂ)) :=
        congrArg (fderiv ℂ g q) hs
      _ = 0 := by simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
  obtain ⟨i, hi⟩ := hentry
  let A := finSplitAt i
  let q' := A.symm q
  have hq' : A q' = q := A.apply_symm_apply q
  let G := g ∘ A
  let F := f ∘ A
  have hfa : AnalyticAt ℂ f (A q') := hq'.symm ▸ hF q hq
  have hga : AnalyticAt ℂ g (A q') := hq'.symm ▸ hG
  have hA := A.toContinuousLinearMap.analyticAt q'
  have hf : AnalyticAt ℂ F q' := hfa.comp hA
  have hg : AnalyticAt ℂ G q' := hga.comp hA
  have hF0 : F q' = 0 := (congrArg f hq').trans hq0
  have hG1 : fderiv ℂ G q' (1, 0) ≠ 0 := by
    have hd : fderiv ℂ G q' = (fderiv ℂ g (A q')).comp A.toContinuousLinearMap :=
      (hga.differentiableAt.hasFDerivAt.comp q' A.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hd, hq']
    change fderiv ℂ g q (A (1, 0)) ≠ 0
    rw [finSplitAt_inl]
    exact hi
  have hqN : U ∈ 𝓝 (A q') := hq'.symm ▸ hU.mem_nhds hq
  obtain ⟨a, ha, ha0, V, hV, hVi, hVa⟩ :=
    exists_analytic_slice_of_regular_zero_equation hf hF0 hg hG1
      (A.continuousAt.preimage_mem_nhds hqN) (fun z hz hf0 => hZeros (A z) hz hf0)
  refine ⟨q, hq, hq0, q'.2, A ∘ a, (A.toContinuousLinearMap.analyticAt _).comp ha,
    (congrArg A ha0).trans hq', V, hV, A.injective.injOn.comp hVi (fun _ _ => Set.mem_univ _), ?_⟩
  intro v hv
  exact hVa _ hv

#print axioms exists_analytic_slice_of_regular_zero_equation
#print axioms exists_analytic_slice_in_analytic_zero_set

end CodexAIGC.ComplexAnalysis
