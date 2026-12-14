import CodexAIGCAnalyticUnivalentDerivative
import Mathlib.Analysis.Calculus.FDeriv.Linear

noncomputable section
set_option autoImplicit false

open Filter Topology ContinuousLinearMap
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

variable {ι : Type*} [Fintype ι]

/-- The target of a locally injective analytic curve that maps its
neighborhood filter onto the full target neighborhood has one coordinate.
The derivative of that coordinate is nonzero. -/
theorem exists_unique_coordinate_of_locally_open_curve
    {G : ℂ → ι → ℂ} {a : ℂ} {U : Set ℂ}
    (hG : AnalyticAt ℂ G a) (hU : U ∈ 𝓝 a) (hinj : Set.InjOn G U)
    (hmap : Filter.map G (𝓝 a) = 𝓝 (G a)) :
    ∃ i : ι, (∀ j : ι, j = i) ∧ deriv (fun z => G z i) a ≠ 0 := by
  classical
  have hnon : ∃ i : ι, ¬ ∀ᶠ z in 𝓝 a, G z i = G a i := by
    by_contra! h
    have hconst : ∀ᶠ z in 𝓝 a, G z = G a :=
      (eventually_all.mpr h).mono (fun z hz => funext hz)
    letI : NeBot (𝓝[≠] a) := NormedField.nhdsNE_neBot a
    have hm : ∀ᶠ z in 𝓝[≠] a, z ∈ U := mem_nhdsWithin_of_mem_nhds hU
    obtain ⟨z, hz, heq, hne⟩ := (hm.and
      ((hconst.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact hne (hinj hz (mem_of_mem_nhds hU) heq)
  obtain ⟨i, hi⟩ := hnon
  have han : AnalyticAt ℂ (fun z => G z i) a :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt (G a)).comp hG
  have hisol : ∀ᶠ z in 𝓝[≠] a, G z i ≠ G a i :=
    (han.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hi
  let V : Set ℂ := {z | G z i = G a i → z = a}
  have hV : V ∈ 𝓝 a := by
    filter_upwards [eventually_nhdsWithin_iff.mp hisol] with z hz
    intro he
    by_contra hne
    exact hz hne he
  have hGV : G '' V ∈ 𝓝 (G a) := by
    rw [← hmap]
    exact Filter.mem_map.mpr (mem_of_superset hV (fun z hz => ⟨z, hz, rfl⟩))
  have huniq (j : ι) : j = i := by
    by_contra hj
    let T : ℂ → ι → ℂ := fun w => Function.update (G a) j w
    have hT : Continuous T := continuous_const.update j continuous_id
    have hT0 : T (G a j) = G a := Function.update_eq_self j (G a)
    have hm : T ⁻¹' (G '' V) ∈ 𝓝 (G a j) :=
      hT.continuousAt.preimage_mem_nhds (hT0.symm ▸ hGV)
    letI : NeBot (𝓝[≠] G a j) := NormedField.nhdsNE_neBot (G a j)
    have hm' : ∀ᶠ w in 𝓝[≠] G a j, w ∈ T ⁻¹' (G '' V) := mem_nhdsWithin_of_mem_nhds hm
    obtain ⟨w, hw, hne⟩ := (hm'.and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, heq⟩ := hw
    have hei : G z i = G a i := (congrFun heq i).trans (Function.update_of_ne (fun h => hj h.symm) _ _)
    have hza : z = a := hz hei
    subst z
    exact hne (by simpa [T] using (congrFun heq j).symm)
  refine ⟨i, huniq, deriv_ne_zero_of_analyticAt_injOn han hU ?_⟩
  intro z hz w hw he
  apply hinj hz hw
  funext j
  rw [huniq j]
  exact he

/-- The full differential of a locally injective and locally open
analytic curve is injective. -/
theorem fderiv_injective_of_locally_open_curve
    {G : ℂ → ι → ℂ} {a : ℂ} {U : Set ℂ}
    (hG : AnalyticAt ℂ G a) (hU : U ∈ 𝓝 a) (hinj : Set.InjOn G U)
    (hmap : Filter.map G (𝓝 a) = 𝓝 (G a)) :
    Function.Injective (fderiv ℂ G a) := by
  obtain ⟨i, _, hi⟩ := exists_unique_coordinate_of_locally_open_curve hG hU hinj hmap
  let L := fderiv ℂ G a
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i
  have hp : HasFDerivAt (fun z => G z i) (p.comp L) a :=
    p.hasFDerivAt.comp a hG.differentiableAt.hasFDerivAt
  have hpd : deriv (fun z => G z i) a = L 1 i := hp.hasDerivAt.deriv
  have hLi : L 1 i ≠ 0 := by
    rw [← hpd]
    exact hi
  apply (injective_iff_map_eq_zero L).2
  intro v hv
  have hmul : v * L 1 i = 0 := by
    have he : L (v • (1 : ℂ)) = 0 := by simpa using hv
    rw [map_smul] at he
    exact congrFun he i
  exact (mul_eq_zero.mp hmul).resolve_right hLi

#print axioms exists_unique_coordinate_of_locally_open_curve
#print axioms fderiv_injective_of_locally_open_curve

end CodexAIGC.ComplexAnalysis
