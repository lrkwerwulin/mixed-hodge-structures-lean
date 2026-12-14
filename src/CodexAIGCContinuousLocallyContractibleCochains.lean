import CodexAIGCContinuousNullhomotopicCochainPrimitives

/-! Classical local contractibility produces actual primitives after an
open neighborhood restriction. The open neighborhood is the interior of
the native null-homotopic neighborhood, so no strong-LC assumption is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace Topology Set
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

lemma locallyContractible_positive_cocycle_locally_exact
    (hLC : LocallyContractibleSpace M) (U : Opens M) (x : M) (hx : x ∈ U)
    (n : ℕ) (φ : ((continuousOpenCochainPresheaf R M).obj (op U)).X (n+1))
    (hφ : (((continuousOpenCochainPresheaf R M).obj (op U)).d (n+1) (n+2)) φ = 0) :
    ∃ (V : Opens M) (hVU : V ≤ U), x ∈ V ∧
      ∃ β : ((continuousOpenCochainPresheaf R M).obj (op V)).X n,
        (((continuousOpenCochainPresheaf R M).obj (op V)).d n (n+1)) β =
          (((continuousOpenCochainPresheaf R M).map (homOfLE hVU).op).f (n+1)) φ := by
  obtain ⟨S,hSU,hS,hnull⟩ := hLC x U (U.isOpen.mem_nhds hx)
  let V : Opens M := ⟨interior S,isOpen_interior⟩
  have hVU : V ≤ U := fun _ h => hSU (interior_subset h)
  have hxV : x ∈ V := mem_interior_iff_mem_nhds.mpr hS
  refine ⟨V,hVU,hxV,?_⟩
  have hvnull : (ContinuousMap.inclusion hVU).Nullhomotopic := by
    exact
      hnull.comp_left (ContinuousMap.inclusion (interior_subset : interior S ⊆ S))
  exact nullhomotopic_positive_cocycle_primitive R
    (TopCat.ofHom (ContinuousMap.inclusion hVU)) hvnull n φ hφ
end CodexAIGC.MixedHodge.ContinuousSingular

