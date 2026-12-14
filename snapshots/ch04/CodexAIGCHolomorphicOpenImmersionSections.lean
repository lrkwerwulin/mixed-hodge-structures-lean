import CodexAIGCHolomorphicOpenImmersionCoordinates
import CodexAIGCHolomorphicPullbackForms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace Topology
open scoped Topology

namespace CodexAIGC.HolomorphicOpenImmersionSections
open MixedHodge.PetersSteenbrink.Ch04 HolomorphicOpenImmersionCoordinates

variable {A B : AnalyticManifold} (f : A.space ⟶ B.space)
  (ho : IsOpenEmbedding f.hom) (hf : IsHolomorphicImmersion A B f)
  (hd : A.dimension = B.dimension) [Nonempty A.space]
  {W : Opens B.space} (hW : (W : Set B.space) ⊆ Set.range f.hom) {p : ℕ}

private abbrev preimage : Opens A.space := Opens.comap f.hom W

theorem continuousAt_inverse {y : B.space} (hy : y ∈ Set.range f.hom) :
    ContinuousAt (inverse f ho) y := by
  let P := ho.toOpenPartialHomeomorph f.hom
  have hy' : y ∈ P.target := by simpa only [P, ho.toOpenPartialHomeomorph_target] using hy
  exact P.continuousOn_invFun.continuousAt (P.open_target.mem_nhds hy')

include hW in
private theorem inverse_mem {y : B.space} (hy : y ∈ W) :
    inverse f ho y ∈ preimage f (W := W) := by
  change f.hom (inverse f ho y) ∈ W
  rw [inverse, IsOpenEmbedding.toOpenPartialHomeomorph_right_inv f.hom ho (hW hy)]
  exact hy

include hf hd hW in
private theorem chart_analytic (g : Chart B) (e : Chart A) (z : Coordinates B)
    (hz : z ∈ g.val.target) (hy : g.val.symm z ∈ W)
    (he : inverse f ho (g.val.symm z) ∈ e.val.source) :
    AnalyticAt ℂ (inverseCoordinate f ho e g) z := by
  let x := inverse f ho (g.val.symm z)
  have hx : f x = g.val.symm z :=
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv f.hom ho (hW hy)
  have hg : f x ∈ g.val.source := by rw [hx]; exact g.val.map_target hz
  have hgz : g.val (f x) = z := by rw [hx, g.val.right_inv hz]
  rw [← hgz]
  exact AnalyticOpenImmersionInverse.inverse_analyticAt f ho hf hd e g x he hg

def coordinates (a : HolomorphicForm A (preimage f (W := W)) p)
    (g : Chart B) (e : Chart A) (z : Coordinates B) : Alt B p :=
  (a.val e (inverseCoordinate f ho e g z)).compContinuousLinearMap
    (fderiv ℂ (inverseCoordinate f ho e g) z)

private def raw (a : HolomorphicForm A (preimage f (W := W)) p)
    (g : Chart B) (z : Coordinates B) : Alt B p := by
  classical
  exact if z ∈ chartDomain B W g then
    coordinates f ho a g (selectedAtlasChart A (inverse f ho (g.val.symm z))) z else 0

include hf hd hW

theorem coordinate_change (a : HolomorphicForm A (preimage f (W := W)) p)
    (g h : Chart B) (e k : Chart A) (z : Coordinates B) (y : B.space)
    (hg : z ∈ g.val.target) (hy : g.val.symm z = y) (hW' : y ∈ W)
    (hh : y ∈ h.val.source)
    (he : inverse f ho y ∈ e.val.source) (hk : inverse f ho y ∈ k.val.source) :
    coordinates f ho a g e z =
      (coordinates f ho a h k (h.val y)).compContinuousLinearMap
        (fderiv ℂ (fun w => h.val (g.val.symm w)) z) := by
  let x := inverse f ho y
  let P := inverseCoordinate f ho e g
  let Q := inverseCoordinate f ho k h
  let T := fun w => h.val (g.val.symm w)
  let S := fun w => k.val (e.val.symm w)
  have hPz : P z = e.val x := congrArg (e.val ∘ inverse f ho) hy
  have hTz : T z = h.val y := congrArg h.val hy
  have hP : AnalyticAt ℂ P z := chart_analytic f ho hf hd hW g e z hg
    (by rwa [hy]) (by rwa [hy])
  have hQ : AnalyticAt ℂ Q (T z) := by
    rw [hTz]
    exact chart_analytic f ho hf hd hW h k _ (h.val.map_source hh)
      (by rwa [h.val.left_inv hh]) (by rwa [h.val.left_inv hh])
  have hT : AnalyticAt ℂ T z :=
    B.analytic_transition g.val g.property h.val h.property _ ⟨hg, by
      change g.val.symm z ∈ h.val.source
      rwa [hy]⟩
  have hS : AnalyticAt ℂ S (P z) := by
    rw [hPz]
    exact A.analytic_transition e.val e.property k.val k.property _
      ⟨e.val.map_source he, by
        change e.val.symm (e.val x) ∈ k.val.source
        rwa [e.val.left_inv he]⟩
  have hcont : ContinuousAt (fun w => inverse f ho (g.val.symm w)) z := by
    apply (continuousAt_inverse f ho (by rw [hy]; exact hW hW')).comp
    exact g.val.continuousOn_invFun.continuousAt (g.val.open_target.mem_nhds hg)
  have hhnear : ∀ᶠ w in nhds z, g.val.symm w ∈ h.val.source :=
    g.val.continuousOn_invFun.continuousAt (g.val.open_target.mem_nhds hg)
      (h.val.open_source.mem_nhds (by
        change g.val.symm z ∈ h.val.source
        rwa [hy]))
  have henear : ∀ᶠ w in nhds z, inverse f ho (g.val.symm w) ∈ e.val.source :=
    hcont (e.val.open_source.mem_nhds (by
      change inverse f ho (g.val.symm z) ∈ e.val.source
      rwa [hy]))
  have hcomp : (S ∘ P) =ᶠ[nhds z] (Q ∘ T) := by
    filter_upwards [hhnear, henear] with w hhw hew
    change k.val (e.val.symm (e.val (inverse f ho (g.val.symm w)))) =
      k.val (inverse f ho (h.val.symm (h.val (g.val.symm w))))
    rw [e.val.left_inv hew, h.val.left_inv hhw]
  have hD := hcomp.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hS.differentiableAt hP.differentiableAt,
      fderiv_comp z hQ.differentiableAt hT.differentiableAt, hPz, hTz] at hD
  have hx : x ∈ interior (preimage f (W := W) : Set A.space) := by
    rw [(preimage f (W := W)).isOpen.interior_eq]
    exact inverse_mem f ho hW hW'
  ext v
  change a.val e (P z) (fun j => fderiv ℂ P z (v j)) =
    a.val k (Q (h.val y)) (fun j => fderiv ℂ Q (h.val y) (fderiv ℂ T z (v j)))
  have hQy : Q (h.val y) = k.val x := by
    change k.val (inverse f ho (h.val.symm (h.val y))) = k.val x
    rw [h.val.left_inv hh]
  rw [hPz, hQy, a.property.1.2 e k x hx he hk]
  congr 1
  funext j
  exact congrArg (fun L : Coordinates B →L[ℂ] Coordinates A => L (v j)) hD

theorem raw_eq (a : HolomorphicForm A (preimage f (W := W)) p)
    (g : Chart B) (e : Chart A) (z : Coordinates B) (hz : z ∈ chartDomain B W g)
    (he : inverse f ho (g.val.symm z) ∈ e.val.source) :
    raw f ho a g z = coordinates f ho a g e z := by
  classical
  rw [raw, if_pos hz]
  have hlocal : (fun w => g.val (g.val.symm w)) =ᶠ[nhds z] id := by
    filter_upwards [g.val.open_target.mem_nhds hz.1] with w hw
    exact g.val.right_inv hw
  have hD : fderiv ℂ (fun w => g.val (g.val.symm w)) z = ContinuousLinearMap.id ℂ (Coordinates B) :=
    hlocal.fderiv_eq.trans (hasFDerivAt_id z).fderiv
  have h := coordinate_change f ho hf hd hW a g g _ e z (g.val.symm z) hz.1 rfl
    (interior_subset hz.2) (g.val.map_target hz.1) (HolomorphicPullbackForms.selected_source _) he
  rw [g.val.right_inv hz.1, hD] at h
  ext v
  exact congrArg (fun a : Alt B p => a v) h

private theorem compatible (a : HolomorphicForm A (preimage f (W := W)) p) :
    FormCompatible B W p (raw f ho a) := by
  classical
  constructor
  · intro g z hz
    exact if_neg hz
  · intro g h y hy hg hh v
    let e := selectedAtlasChart A (inverse f ho y)
    have he : inverse f ho y ∈ e.val.source := HolomorphicPullbackForms.selected_source _
    have hzg : g.val y ∈ chartDomain B W g :=
      ⟨g.val.map_source hg, by
        change g.val.symm (g.val y) ∈ interior (W : Set B.space)
        rwa [g.val.left_inv hg]⟩
    have hzh : h.val y ∈ chartDomain B W h :=
      ⟨h.val.map_source hh, by
        change h.val.symm (h.val y) ∈ interior (W : Set B.space)
        rwa [h.val.left_inv hh]⟩
    rw [raw_eq f ho hf hd hW a g e _ hzg (by rwa [g.val.left_inv hg]),
      raw_eq f ho hf hd hW a h e _ hzh (by rwa [h.val.left_inv hh])]
    exact congrArg (fun a : Alt B p => a v)
      (coordinate_change f ho hf hd hW a g h e e (g.val y) y hzg.1
        (g.val.left_inv hg) (interior_subset hy) hh he he)

private theorem analytic (a : HolomorphicForm A (preimage f (W := W)) p)
    (g : Chart B) (z : Coordinates B) (hz : z ∈ chartDomain B W g) :
    AnalyticAt ℂ (raw f ho a g) z := by
  let y := g.val.symm z
  let x := inverse f ho y
  let e := selectedAtlasChart A x
  have hy : y ∈ W := interior_subset hz.2
  have he : x ∈ e.val.source := HolomorphicPullbackForms.selected_source _
  let P := inverseCoordinate f ho e g
  have hP : AnalyticAt ℂ P z := chart_analytic f ho hf hd hW g e z hz.1 hy he
  have ha : AnalyticAt ℂ (a.val e) (P z) := by
    apply a.property.2
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x) ∈ interior (preimage f (W := W) : Set A.space)
    rw [e.val.left_inv he, (preimage f (W := W)).isOpen.interior_eq]
    exact inverse_mem f ho hW hy
  have haP : AnalyticAt ℂ (fun w => a.val e (P w)) z := ha.comp hP
  have hval : AnalyticAt ℂ (coordinates f ho a g e) z :=
    AnalyticAlternatingPullback.analyticAt p haP hP.fderiv
  have hcont : ContinuousAt (fun w => inverse f ho (g.val.symm w)) z := by
    apply (continuousAt_inverse f ho (hW hy)).comp
    exact g.val.continuousOn_invFun.continuousAt (g.val.open_target.mem_nhds hz.1)
  apply hval.congr
  filter_upwards [(g.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz,
      hcont (e.val.open_source.mem_nhds he)] with w hw hew
  exact (raw_eq f ho hf hd hW a g e w hw hew).symm

def form (a : HolomorphicForm A (preimage f (W := W)) p) : HolomorphicForm B W p :=
  ⟨raw f ho a, compatible f ho hf hd hW a, fun g z hz => analytic f ho hf hd hW a g z hz⟩

theorem form_value (a : HolomorphicForm A (preimage f (W := W)) p)
    (g : Chart B) (e : Chart A) (y : B.space) (hy : y ∈ W)
    (hg : y ∈ g.val.source) (he : inverse f ho y ∈ e.val.source) :
    (form f ho hf hd hW a).val g (g.val y) = coordinates f ho a g e (g.val y) := by
  apply raw_eq f ho hf hd hW a g e
  · refine ⟨g.val.map_source hg, ?_⟩
    change g.val.symm (g.val y) ∈ interior (W : Set B.space)
    rw [g.val.left_inv hg, W.isOpen.interior_eq]
    exact hy
  · rwa [g.val.left_inv hg]

end CodexAIGC.HolomorphicOpenImmersionSections
