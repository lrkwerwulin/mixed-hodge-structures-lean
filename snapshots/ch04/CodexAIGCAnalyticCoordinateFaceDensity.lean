import CodexAIGCAnalyticCoordinateFaceRestriction
import CodexAIGCLogarithmicFaceMonomials

noncomputable section
set_option autoImplicit false

open scoped Topology BigOperators
open Filter

namespace CodexAIGC.AnalyticCoordinateFaceDensity

open AlternatingCoordinateExpansion

variable {d : ℕ}

/-- The part of a coordinate face that lies on no further coordinate hyperplane. -/
def regular (J : Finset (Fin d)) : Set (E d) :=
  {z | (∀ i ∈ J, z i = 0) ∧ (∀ i, i ∉ J → z i ≠ 0)}

theorem closure_regular (J : Finset (Fin d)) :
    closure (regular J) = {z : E d | ∀ i ∈ J, z i = 0} := by
  let S : Fin d → Set ℂ := fun i => if i ∈ J then {0} else ({0} : Set ℂ)ᶜ
  have hR : regular J = Set.pi Set.univ S := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩ i _
      by_cases h : i ∈ J
      · simpa only [S, if_pos h, Set.mem_singleton_iff] using hz i h
      · simpa only [S, if_neg h, Set.mem_compl_iff, Set.mem_singleton_iff] using hn i h
    · intro hz
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa only [S, if_pos hi, Set.mem_singleton_iff] using hz i (Set.mem_univ i)
      · simpa only [S, if_neg hi, Set.mem_compl_iff, Set.mem_singleton_iff]
          using hz i (Set.mem_univ i)
  rw [hR, closure_pi_set]
  ext z
  constructor
  · intro hz i hi
    simpa only [S, if_pos hi, closure_singleton, Set.mem_singleton_iff]
      using hz i (Set.mem_univ i)
  · intro hz i _
    by_cases h : i ∈ J
    · simpa only [S, if_pos h, closure_singleton, Set.mem_singleton_iff] using hz i h
    · change z i ∈ closure (S i)
      rw [show S i = ({0} : Set ℂ)ᶜ from if_neg h, (dense_compl_singleton (0 : ℂ)).closure_eq]
      trivial

theorem extend_zero (J : Finset (Fin d)) {x : E d} {f : E d → ℂ}
    (hx : ∀ i ∈ J, x i = 0) (hf : ContinuousAt f x)
    (hz : ∀ᶠ z in 𝓝 x, z ∈ regular J → f z = 0) : f x = 0 := by
  have hcl : x ∈ closure (regular J) := by rw [closure_regular]; exact hx
  haveI : NeBot (𝓝[regular J] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hEq : f =ᶠ[𝓝[regular J] x] (fun _ => 0) := by
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hreg
    exact hz hreg
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hEq.symm)

/-- A coefficient whose normalized value vanishes on its face lies in the
coordinate ideal of that face as an analytic germ. -/
theorem coefficient_mem_faceIdeal (B J : Finset (Fin d)) {x : E d} {f : E d → ℂ}
    (hx : ∀ i ∈ J, x i = 0) (hf : AnalyticAt ℂ f x)
    (he : ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) → (∏ i ∈ B \ J, z i) * f z = 0) :
    ∃ g : Fin d → E d → ℂ, (∀ i ∈ J, AnalyticAt ℂ (g i) x) ∧
      ∀ᶠ z in 𝓝 x, f z = ∑ i ∈ J, z i * g i z := by
  apply (AnalyticCoordinateFaceRestriction.vanishing_iff hx hf).mp
  filter_upwards [hf.eventually_continuousAt, he.eventually_nhds] with y hy hE hz
  apply extend_zero J hz hy
  filter_upwards [hE] with z hEz hzreg
  have hprod : (∏ i ∈ B \ J, z i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i hi => hzreg.2 i (Finset.mem_sdiff.1 hi).2)
  exact (mul_eq_zero.mp (hEz hzreg.1)).resolve_left hprod

#print axioms closure_regular
#print axioms coefficient_mem_faceIdeal

end CodexAIGC.AnalyticCoordinateFaceDensity
