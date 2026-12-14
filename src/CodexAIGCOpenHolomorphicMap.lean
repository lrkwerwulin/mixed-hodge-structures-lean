import CodexAIGCPetersSteenbrinkCh04CoefficientCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.OpenHolomorphicMap
open MixedHodge.PetersSteenbrink.Ch04

theorem map {X Y : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (E : SimpleNormalCrossingDivisor Y) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f)
    (g : (openComplementManifold D).space ⟶ (openComplementManifold E).space)
    (hg : ∀ x, (g x).val = f x.val) :
    IsHolomorphicMap (openComplementManifold D) (openComplementManifold E) g := by
  intro e k z hz
  obtain ⟨a,ha,hx⟩ := X.covers (e.val.symm z).val
  obtain ⟨b,hb,hy⟩ := Y.covers (f (e.val.symm z).val)
  let a' : Chart X := ⟨a,ha⟩
  let b' : Chart Y := ⟨b,hb⟩
  let φ : Coordinates X → Coordinates X := fun w => a (e.val.symm w).val
  let ψ : Coordinates X → Coordinates Y := fun w => b (f (a.symm w))
  have hφ : AnalyticAt ℂ φ z := (e.property a').1 z ⟨hz.1,hx⟩
  have hψ : AnalyticAt ℂ ψ (φ z) := by
    apply hf a' b'
    refine ⟨a.map_source hx,?_⟩
    change f (a.symm (a (e.val.symm z).val)) ∈ b.source
    rw [a.left_inv hx]
    exact hy
  let y := g (e.val.symm z)
  let br := b.subtypeRestr (show Nonempty E.openComplement from ⟨y⟩)
  let t := k.val.symm.trans br
  have hky : y ∈ k.val.source := hz.2
  have hby : y.val ∈ b.source := by
    rw [hg]
    exact hy
  have ht : k.val y ∈ t.source := by
    refine ⟨k.val.map_source hky,?_⟩
    change k.val.symm (k.val y) ∈ br.source
    rw [k.val.left_inv hky]
    simpa only [br,OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hby
  have hta : AnalyticAt ℂ t (k.val y) := by
    apply (k.property b').1
    refine ⟨k.val.map_source hky,?_⟩
    change (k.val.symm (k.val y)).val ∈ b.source
    rw [k.val.left_inv hky]
    exact hby
  have htb : Function.Bijective (fderiv ℂ t (k.val y)) := by
    apply (k.property b').2
    refine ⟨k.val.map_source hky,?_⟩
    change (k.val.symm (k.val y)).val ∈ b.source
    rw [k.val.left_inv hky]
    exact hby
  have hinv := AnalyticLocalEquivalence.analyticAt_symm t ht hta htb
  have hval : t (k.val y) = ψ (φ z) := by
    change b (k.val.symm (k.val y)).val = b (f (a.symm (a (e.val.symm z).val)))
    rw [k.val.left_inv hky,a.left_inv hx,hg]
  rw [hval] at hinv
  have heq : (fun w => t.symm (ψ (φ w))) =ᶠ[nhds z]
      (fun w => k.val (g (e.val.symm w))) := by
    have hopen : IsOpen (e.val.target ∩
        (fun w => (e.val.symm w).val) ⁻¹' (a.source ∩ f ⁻¹' b.source)) := by
      change IsOpen (e.val.target ∩ e.val.symm ⁻¹'
        (Subtype.val ⁻¹' (a.source ∩ f ⁻¹' b.source)))
      apply e.val.isOpen_inter_preimage_symm
      exact (a.open_source.inter (b.open_source.preimage f.hom.continuous)).preimage
        continuous_subtype_val
    filter_upwards [hopen.mem_nhds ⟨hz.1,hx,hy⟩] with w hw
    have hbr : g (e.val.symm w) ∈ br.source := by
      have hv : (g (e.val.symm w)).val ∈ b.source := by
        rw [hg]
        exact hw.2.2
      simpa only [br,OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hv
    change k.val (br.symm (b (f (a.symm (a (e.val.symm w).val)))) ) = _
    rw [a.left_inv hw.2.1,← hg (e.val.symm w)]
    exact congrArg k.val (br.left_inv hbr)
  exact ((hinv.comp hψ).comp hφ).congr heq

end CodexAIGC.OpenHolomorphicMap
