import CodexAIGCContinuousLocallyContractibleCochains

/-! Closed degree-zero cochains become actual constant-map pullbacks on
smaller open neighborhoods, derived from the native homotopy equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace Topology Set
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

lemma nullhomotopic_closed_zero_cochain_constant {X Y : TopCat.{0}}
    (f : X ⟶ Y) (hf : f.hom.Nullhomotopic)
    (φ : ((continuousCochainFunctor R).obj (op Y)).X 0)
    (hφ : (((continuousCochainFunctor R).obj (op Y)).d 0 1) φ = 0) :
    ∃ y : Y, (((continuousCochainFunctor R).map f.op).f 0) φ =
      (((continuousCochainFunctor R).map
        (TopCat.ofHom (ContinuousMap.const X y)).op).f 0) φ := by
  obtain ⟨y,⟨H⟩⟩ := hf
  refine ⟨y,?_⟩
  have h := ConcreteCategory.congr_hom ((continuousCochainHomotopy R H).comm 0) φ
  rw [Homotopy.prevD_zero_cochainComplex,Homotopy.dNext_cochainComplex] at h
  change _ = (continuousCochainHomotopy R H).hom 1 0
    ((((continuousCochainFunctor R).obj (op Y)).d 0 1) φ) + 0 + _ at h
  simp only [hφ,map_zero,zero_add] at h
  convert h using 1
  rfl

lemma locallyContractible_closed_zero_cochain_locally_constant
    {M : Type} [TopologicalSpace M] (hLC : LocallyContractibleSpace M)
    (U : Opens M) (x : M) (hx : x ∈ U)
    (φ : ((continuousOpenCochainPresheaf R M).obj (op U)).X 0)
    (hφ : (((continuousOpenCochainPresheaf R M).obj (op U)).d 0 1) φ = 0) :
    ∃ (V : Opens M) (hVU : V ≤ U), x ∈ V ∧ ∃ y : U,
      (((continuousOpenCochainPresheaf R M).map (homOfLE hVU).op).f 0) φ =
        (((continuousCochainFunctor R).map
          (TopCat.ofHom (ContinuousMap.const V y)).op).f 0) φ := by
  obtain ⟨S,hSU,hS,hnull⟩ := hLC x U (U.isOpen.mem_nhds hx)
  let V : Opens M := ⟨interior S,isOpen_interior⟩
  have hVU : V ≤ U := fun _ h => hSU (interior_subset h)
  refine ⟨V,hVU,mem_interior_iff_mem_nhds.mpr hS,?_⟩
  have hvnull : (ContinuousMap.inclusion hVU).Nullhomotopic :=
    hnull.comp_left (ContinuousMap.inclusion (interior_subset : interior S ⊆ S))
  exact nullhomotopic_closed_zero_cochain_constant R
    (TopCat.ofHom (ContinuousMap.inclusion hVU)) hvnull φ hφ
end CodexAIGC.MixedHodge.ContinuousSingular

