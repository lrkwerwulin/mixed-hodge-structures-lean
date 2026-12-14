import CodexAIGCAlternatingCoordinateExpansion
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open Filter
namespace CodexAIGC.CoordinateHyperplaneDense
open AlternatingCoordinateExpansion

def regular {d : ℕ} (k : Fin d) : Set (E d) :=
  {z | z k = 0 ∧ ∀ j, j ≠ k → z j ≠ 0}

theorem closure_regular {d : ℕ} (k : Fin d) :
    closure (regular k) = {z : E d | z k = 0} := by
  classical
  let S : Fin d → Set ℂ := fun j => if j=k then {0} else ({0} : Set ℂ)ᶜ
  have hR : regular k = Set.pi Set.univ S := by
    ext z
    constructor
    · rintro ⟨hz,hn⟩ j hj
      by_cases h : j=k
      · simpa [S,h] using hz
      · simpa only [S,if_neg h,Set.mem_compl_iff,Set.mem_singleton_iff] using hn j h
    · intro hz
      refine ⟨?_,?_⟩
      · simpa only [S,if_pos rfl,Set.mem_singleton_iff] using hz k (Set.mem_univ k)
      · intro j hj
        simpa only [S,if_neg hj,Set.mem_compl_iff,Set.mem_singleton_iff]
          using hz j (Set.mem_univ j)
  rw [hR,closure_pi_set]
  ext z
  constructor
  · intro hz
    have hk := hz k (Set.mem_univ k)
    simpa only [S,if_pos rfl,closure_singleton,Set.mem_singleton_iff,Set.mem_setOf_eq] using hk
  · intro hz j hj
    by_cases h : j=k
    · simpa [S,h] using hz
    · dsimp only [S]
      rw [if_neg h,(dense_compl_singleton (0 : ℂ)).closure_eq]
      trivial

theorem extend_zero {d : ℕ} (k : Fin d) (x : E d) {f : E d → ℂ}
    (hx : x k = 0) (hf : ContinuousAt f x)
    (hz : ∀ᶠ z in 𝓝 x, z k = 0 → (∀ j, j ≠ k → z j ≠ 0) → f z = 0) : f x=0 := by
  have hxC : x ∈ closure (regular k) := by rw [closure_regular]; exact hx
  haveI : NeBot (𝓝[regular k] x) := mem_closure_iff_nhdsWithin_neBot.mp hxC
  have he : f =ᶠ[𝓝[regular k] x] (fun _ => 0) := by
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hreg
    exact hz hreg.1 hreg.2
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' he.symm)

end CodexAIGC.CoordinateHyperplaneDense
