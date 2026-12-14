import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

private theorem exists_analyticRootAtOne (n : ℕ) (hn : n ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 1 ∧ u 1 = 1 ∧
      ∀ᶠ w : ℂ in 𝓝 1, (u w)^n = w := by
  let p : ℂ → ℂ := fun z => z^n
  have hp : AnalyticAt ℂ p 1 := (analyticAt_id (𝕜 := ℂ) (z := (1 : ℂ))).fun_pow n
  have hd : deriv p 1 = (n : ℂ) := by
    simp [p]
  have hd0 : deriv p 1 ≠ 0 := by
    rw [hd]
    exact Nat.cast_ne_zero.mpr hn
  let h := hp.hasStrictDerivAt
  let u := h.localInverse p (deriv p 1) 1 hd0
  have hu : AnalyticAt ℂ u 1 := by
    have ha := hp.analyticAt_localInverse hd0
    change AnalyticAt ℂ u (p 1) at ha
    simpa [p] using ha
  have hul : ∀ᶠ z in 𝓝 (1 : ℂ), u (p z) = z :=
    HasStrictDerivAt.eventually_left_inverse (hf := h) hd0
  have hur : ∀ᶠ z in 𝓝 (p 1), p (u z) = z :=
    HasStrictDerivAt.eventually_right_inverse (hf := h) hd0
  exact ⟨u, hu, by simpa [p] using hul.self_of_nhds, by simpa [p] using hur⟩

private theorem pow_not_injOn_near_zero (n : ℕ) (hn : 1 < n)
    {s : Set ℂ} (hs : s ∈ 𝓝 (0 : ℂ)) :
    ¬ Set.InjOn (fun z : ℂ => z^n) s := by
  intro hinj
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have hpre : ∀ᶠ z : ℂ in 𝓝 0, ζ * z ∈ s := by
    have hcont : ContinuousAt (fun z : ℂ => ζ * z) 0 :=
      continuousAt_const.mul continuousAt_id
    have hmem : ∀ᶠ y : ℂ in 𝓝 (ζ * (0 : ℂ)), y ∈ s := by
      rw [mul_zero]
      exact hs
    exact hcont.tendsto.eventually hmem
  letI : NeBot (𝓝[≠] (0 : ℂ)) := NormedField.nhdsNE_neBot 0
  have hmem : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ s := mem_nhdsWithin_of_mem_nhds hs
  obtain ⟨a, ha, hζa, ha0⟩ := (hmem.and
    ((hpre.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hpow : (ζ * a)^n = a^n := by rw [mul_pow, hζ.pow_eq_one, one_mul]
  have heq : ζ * a = a := hinj hζa ha hpow
  exact hζ.ne_one hn (mul_right_cancel₀ ha0 (heq.trans (one_mul a).symm))

/-- A complex-analytic scalar function that is injective on a neighborhood
has nonzero complex derivative at the center. -/
theorem deriv_ne_zero_of_analyticAt_injOn {f : ℂ → ℂ} {z : ℂ} {s : Set ℂ}
    (hf : AnalyticAt ℂ f z) (hs : s ∈ 𝓝 z) (hinj : Set.InjOn f s) :
    deriv f z ≠ 0 := by
  intro hzero
  let f₀ : ℂ → ℂ := fun w => f w - f z
  have hf₀ : AnalyticAt ℂ f₀ z := hf.sub analyticAt_const
  have hnon : ¬ ∀ᶠ w in 𝓝 z, f₀ w = 0 := by
    intro hconst
    letI : NeBot (𝓝[≠] z) := NormedField.nhdsNE_neBot z
    have hmem : ∀ᶠ w in 𝓝[≠] z, w ∈ s := mem_nhdsWithin_of_mem_nhds hs
    obtain ⟨w, hw, hwf, hwz⟩ := (hmem.and
      ((hconst.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact hwz (hinj hw (mem_of_mem_nhds hs) (sub_eq_zero.mp hwf))
  obtain ⟨n, g, hg, hg0, h⟩ := hf₀.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnon
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    exact hg0 (by simpa [f₀] using h.self_of_nhds.symm)
  have hn1 : n ≠ 1 := by
    intro hn
    subst n
    have heq : f =ᶠ[𝓝 z] (fun w => f z + (w - z) * g w) := by
      filter_upwards [h] with w hw
      change f w - f z = (w - z)^1 • g w at hw
      rw [pow_one, smul_eq_mul] at hw
      exact ((sub_eq_iff_eq_add.mp hw).trans (add_comm _ _))
    have hd : HasDerivAt (fun w => f z + (w - z) * g w) (g z) z := by
      simpa only [sub_self, one_mul, zero_mul, add_zero] using
        (HasDerivAt.fun_mul ((hasDerivAt_id' z).sub_const z)
          hg.differentiableAt.hasDerivAt).const_add (f z)
    exact hg0 (hd.deriv.symm.trans (heq.deriv_eq.symm.trans hzero))
  have hn : 1 < n := by omega
  obtain ⟨u, hu, hu1, huroot⟩ := exists_analyticRootAtOne n hn0
  let k : ℂ → ℂ := fun w => g w / g z
  have hk : AnalyticAt ℂ k z := hg.div_const
  have hk1 : k z = 1 := div_self hg0
  have huu : AnalyticAt ℂ u (k z) := hk1.symm ▸ hu
  have huk : AnalyticAt ℂ (fun w => u (k w)) z := huu.comp hk
  let v : ℂ → ℂ := fun w => (w - z) * u (k w)
  have hv : AnalyticAt ℂ v z := (analyticAt_id.sub analyticAt_const).mul huk
  have v0 : v z = 0 := by simp [v]
  have hvd : HasDerivAt v 1 z := by
    simpa only [v, hk1, hu1, sub_self, one_mul, zero_mul, add_zero] using
      HasDerivAt.fun_mul ((hasDerivAt_id' z).sub_const z) huk.differentiableAt.hasDerivAt
  have hvd0 : deriv v z ≠ 0 := by rw [hvd.deriv]; exact one_ne_zero
  have hmap : Filter.map v (𝓝 z) = 𝓝 (0 : ℂ) := by
    rw [← v0]
    exact HasStrictDerivAt.map_nhds_eq (hf := hv.hasStrictDerivAt) hvd0
  have hroot : ∀ᶠ w in 𝓝 z, (u (k w))^n = k w := by
    have hh : ∀ᶠ a : ℂ in 𝓝 (k z), (u a)^n = a := by rw [hk1]; exact huroot
    exact hk.continuousAt.tendsto.eventually hh
  have hfactor : ∀ᶠ w in 𝓝 z, f w = f z + (v w)^n * g z := by
    filter_upwards [h, hroot] with w hw hur
    change f w - f z = (w - z)^n • g w at hw
    have hm : (v w)^n * g z = (w - z)^n * g w := by
      change ((w - z) * u (k w))^n * g z = _
      rw [mul_pow, hur, mul_assoc]
      change (w - z)^n * (g w / g z * g z) = _
      rw [div_mul_cancel₀ _ hg0]
    rw [hm]
    exact ((sub_eq_iff_eq_add.mp hw).trans (add_comm _ _))
  let U : Set ℂ := {w ∈ s | f w = f z + (v w)^n * g z}
  have hU : U ∈ 𝓝 z := inter_mem hs hfactor
  have hV : v '' U ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]
    exact Filter.mem_map.mpr (mem_of_superset hU (fun w hw => ⟨w, hw, rfl⟩))
  apply pow_not_injOn_near_zero n hn hV
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  apply congrArg v (hinj ha.1 hb.1 ?_)
  change (v a)^n = (v b)^n at hab
  rw [ha.2, hb.2, hab]

#print axioms deriv_ne_zero_of_analyticAt_injOn

end CodexAIGC.ComplexAnalysis
