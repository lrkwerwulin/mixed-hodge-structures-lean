import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicFormGluing
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {p : ℕ} {ι : Type} (U : ι → Opens X.space)
  (sf : ∀ i, HolomorphicForm X (U i) p)
  (hs : TopCat.Presheaf.IsCompatible (holomorphicFormPresheaf X p) U sf)

def index (x : X.space) (hx : x ∈ iSup U) : ι := Classical.choose (Opens.mem_iSup.mp hx)

theorem index_mem (x : X.space) (hx : x ∈ iSup U) : x ∈ U (index U x hx) :=
  Classical.choose_spec (Opens.mem_iSup.mp hx)

def raw (e : Chart X) (z : Coordinates X) : Alt X p :=
  if hz : z ∈ chartDomain X (iSup U : Opens X.space) e then
    (sf (index U (e.val.symm z) (interior_subset hz.2))).val e z else 0

include hs

theorem raw_eq (i : ι) (e : Chart X) (z : Coordinates X)
    (hi : z ∈ chartDomain X (U i) e) : raw U sf e z = (sf i).val e z := by
  have hz : z ∈ chartDomain X (iSup U : Opens X.space) e :=
    ⟨hi.1,interior_mono (le_iSup U i) hi.2⟩
  let j := index U (e.val.symm z) (interior_subset hz.2)
  have hj : e.val.symm z ∈ U j := index_mem U _ _
  have hzi : e.val.symm z ∈ U i := interior_subset hi.2
  have hij : z ∈ chartDomain X (U j ⊓ U i) e := by
    refine ⟨hi.1,?_⟩
    change e.val.symm z ∈ interior ((U j ⊓ U i : Opens X.space) : Set X.space)
    rw [(U j ⊓ U i).isOpen.interior_eq]
    exact ⟨hj,hzi⟩
  have hh := congrArg (fun a : HolomorphicForm X (U j ⊓ U i) p => a.val e z) (hs j i)
  change (if z ∈ chartDomain X (U j ⊓ U i) e then (sf j).val e z else 0) =
    (if z ∈ chartDomain X (U j ⊓ U i) e then (sf i).val e z else 0) at hh
  rw [if_pos hij,if_pos hij] at hh
  exact (dif_pos hz).trans hh

theorem compatible : FormCompatible X (iSup U : Opens X.space) p (raw U sf) := by
  constructor
  · intro e z hz
    exact dif_neg hz
  · intro e g x hx he hg v
    have hxU : x ∈ iSup U := interior_subset hx
    let i := index U x hxU
    have hxi : x ∈ U i := index_mem U x hxU
    have heV : e.val x ∈ chartDomain X (U i) e := by
      refine ⟨e.val.map_source he,?_⟩
      change e.val.symm (e.val x) ∈ interior (U i : Set X.space)
      rw [e.val.left_inv he,(U i).isOpen.interior_eq]
      exact hxi
    have hgV : g.val x ∈ chartDomain X (U i) g := by
      refine ⟨g.val.map_source hg,?_⟩
      change g.val.symm (g.val x) ∈ interior (U i : Set X.space)
      rw [g.val.left_inv hg,(U i).isOpen.interior_eq]
      exact hxi
    rw [raw_eq U sf hs i e _ heV,raw_eq U sf hs i g _ hgV]
    exact (sf i).property.1.2 e g x (by rw [(U i).isOpen.interior_eq];exact hxi) he hg v

theorem analytic (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X (iSup U : Opens X.space) e) : AnalyticAt ℂ (raw U sf e) z := by
  let i := index U (e.val.symm z) (interior_subset hz.2)
  have hi : e.val.symm z ∈ U i := index_mem U _ _
  have hzi : z ∈ chartDomain X (U i) e := by
    refine ⟨hz.1,?_⟩
    change e.val.symm z ∈ interior (U i : Set X.space)
    rw [(U i).isOpen.interior_eq]
    exact hi
  have heq : raw U sf e =ᶠ[nhds z] (sf i).val e := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hzi] with w hw
    exact raw_eq U sf hs i e w hw
  exact ((sf i).property.2 e z hzi).congr heq.symm

def form : HolomorphicForm X (iSup U : Opens X.space) p :=
  ⟨raw U sf,compatible U sf hs,fun e z hz => analytic U sf hs e z hz⟩

theorem restriction (i : ι) : formRestrict X (le_iSup U i) p (form U sf hs) = sf i := by
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X (U i) e then raw U sf e z else 0) = (sf i).val e z
  by_cases hz : z ∈ chartDomain X (U i) e
  · rw [if_pos hz]
    exact raw_eq U sf hs i e z hz
  · rw [if_neg hz]
    exact ((sf i).property.1.1 e z hz).symm

theorem unique (s : HolomorphicForm X (iSup U : Opens X.space) p)
    (h : ∀ i, formRestrict X (le_iSup U i) p s = sf i) : s = form U sf hs := by
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (iSup U : Opens X.space) e
  · let i := index U (e.val.symm z) (interior_subset hz.2)
    have hi : e.val.symm z ∈ U i := index_mem U _ _
    have hzi : z ∈ chartDomain X (U i) e := by
      refine ⟨hz.1,?_⟩
      change e.val.symm z ∈ interior (U i : Set X.space)
      rw [(U i).isOpen.interior_eq]
      exact hi
    have hh := congrArg (fun a : HolomorphicForm X (U i) p => a.val e z) (h i)
    change (if z ∈ chartDomain X (U i) e then s.val e z else 0) = (sf i).val e z at hh
    rw [if_pos hzi] at hh
    exact hh.trans (raw_eq U sf hs i e z hzi).symm
  · exact (s.property.1.1 e z hz).trans ((form U sf hs).property.1.1 e z hz).symm

omit hs in
theorem isSheaf (X : AnalyticManifold) (p : ℕ) : (holomorphicFormPresheaf X p).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (holomorphicFormPresheaf X p)).2
  intro ι U sf hs
  refine ⟨form U sf hs,?_,?_⟩
  · exact restriction U sf hs
  · intro s h
    exact unique U sf hs s h

end CodexAIGC.HolomorphicFormGluing
