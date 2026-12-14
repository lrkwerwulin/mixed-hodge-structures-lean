import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCHolomorphicFormGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.PuncturedFormGluing
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) {p : ℕ} {ι : Type}
  (U : ι → Opens X.space) (sf : ∀ i, HolomorphicForm X ((U i : Set X.space) ∩ D.openComplement) p)
  (hs : TopCat.Presheaf.IsCompatible (puncturedFormPresheaf D p) U sf)

def opens (i : ι) : Opens X.space := U i ⊓ D.openComplement

include hs in
theorem compatible : TopCat.Presheaf.IsCompatible (holomorphicFormPresheaf X p) (opens D U) sf := by
  intro i j
  apply Subtype.ext
  funext e z
  have hh := congrArg
    (fun a : HolomorphicForm X (((U i ⊓ U j : Opens X.space) : Set X.space) ∩ D.openComplement) p => a.val e z)
    (hs i j)
  change (if z ∈ chartDomain X (((U i ⊓ U j : Opens X.space) : Set X.space) ∩ D.openComplement) e
      then (sf i).val e z else 0) =
    (if z ∈ chartDomain X (((U i ⊓ U j : Opens X.space) : Set X.space) ∩ D.openComplement) e
      then (sf j).val e z else 0) at hh
  change (if z ∈ chartDomain X (opens D U i ⊓ opens D U j : Opens X.space) e then (sf i).val e z else 0) =
    (if z ∈ chartDomain X (opens D U i ⊓ opens D U j : Opens X.space) e then (sf j).val e z else 0)
  have he : ((opens D U i ⊓ opens D U j : Opens X.space) : Set X.space) =
      ((U i ⊓ U j : Opens X.space) : Set X.space) ∩ D.openComplement := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩
  rw [he]
  exact hh

theorem domain_le : ((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement ⊆
    (iSup (opens D U) : Opens X.space) := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx.1
  exact Opens.mem_iSup.mpr ⟨i,hi,hx.2⟩

def form : HolomorphicForm X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) p :=
  formRestrict X (domain_le D U) p (HolomorphicFormGluing.form (opens D U) sf (compatible D U sf hs))

theorem restriction (i : ι) :
    formRestrict X (Set.inter_subset_inter_left _ (le_iSup U i)) p (form D U sf hs) = sf i := by
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e then
    (if z ∈ chartDomain X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) e then
      HolomorphicFormGluing.raw (opens D U) sf e z else 0) else 0) = (sf i).val e z
  by_cases hz : z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e
  · have hV : z ∈ chartDomain X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) e :=
      ⟨hz.1,interior_mono (Set.inter_subset_inter_left _ (le_iSup U i)) hz.2⟩
    rw [if_pos hz,if_pos hV]
    exact HolomorphicFormGluing.raw_eq (opens D U) sf (compatible D U sf hs) i e z hz
  · exact (if_neg hz).trans ((sf i).property.1.1 e z hz).symm

theorem unique (b : HolomorphicForm X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) p)
    (hb : ∀ i, formRestrict X (Set.inter_subset_inter_left _ (le_iSup U i)) p b = sf i) :
    b = form D U sf hs := by
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) e
  · have hy : e.val.symm z ∈ iSup U := (interior_subset hz.2).1
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    have hzi : z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e := by
      refine ⟨hz.1,?_⟩
      rw [interior_inter,(U i).isOpen.interior_eq,D.openComplement.isOpen.interior_eq]
      exact ⟨hi,(interior_subset hz.2).2⟩
    have hh := (hb i).trans (restriction D U sf hs i).symm
    have hv := congrArg (fun a : HolomorphicForm X ((U i : Set X.space) ∩ D.openComplement) p => a.val e z) hh
    change (if z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e then b.val e z else 0) =
      (if z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e then (form D U sf hs).val e z else 0) at hv
    simpa only [if_pos hzi] using hv
  · exact (b.property.1.1 e z hz).trans ((form D U sf hs).property.1.1 e z hz).symm

theorem isSheaf (X : AnalyticManifold) (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.space) (puncturedFormPresheaf D p) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hs
  exact ⟨form D U sf hs,restriction D U sf hs,fun b hb => unique D U sf hs b hb⟩

end CodexAIGC.PuncturedFormGluing
