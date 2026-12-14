import CodexAIGCAlternatingCoordinateExpansion
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Filter
open scoped Topology
namespace CodexAIGC.CoordinateProductDense
open AlternatingCoordinateExpansion

theorem nonzero_coordinates (d : ℕ) : Dense {z : E d | ∀ i, z i ≠ 0} := by
  have h := dense_pi (Set.univ : Set (Fin d))
    (fun _ _ => dense_compl_singleton (0 : ℂ))
  have hs : Set.pi (Set.univ : Set (Fin d)) (fun _ => ({0} : Set ℂ)ᶜ) =
      {z : E d | ∀ i, z i ≠ 0} := by
    ext z
    simp only [Set.mem_pi,Set.mem_univ,Set.mem_compl_iff,Set.mem_singleton_iff,
      forall_true_left,Set.mem_setOf_eq]
  rw [hs] at h
  exact h

theorem nonzero_product {d : ℕ} (S : Finset (Fin d)) :
    Dense {z : E d | (∏ i ∈ S, z i) ≠ 0} := by
  apply (nonzero_coordinates d).mono
  intro z hz
  exact Finset.prod_ne_zero_iff.mpr (fun i hi => hz i)

theorem extend_equality {d : ℕ} (S : Finset (Fin d)) (x : E d)
    {F : Type} [TopologicalSpace F] [T2Space F] {f g : E d → F}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : ∀ᶠ z in 𝓝 x, (∏ i ∈ S, z i) ≠ 0 → f z=g z) : f x=g x := by
  let U : Set (E d) := {z | (∏ i ∈ S, z i) ≠ 0}
  haveI : NeBot (𝓝[U] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (nonzero_product S x)
  have he' : f =ᶠ[𝓝[U] x] g := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z hz hU
    exact hz hU
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm)

end CodexAIGC.CoordinateProductDense
