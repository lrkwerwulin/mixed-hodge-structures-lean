import CodexAIGCSimplePoleLocality
import CodexAIGCHolomorphicFormGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.LogFormGluing
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) {p : ℕ} {ι : Type}
  (U : ι → Opens X.space) (sf : ∀ i, LogarithmicForm D (U i) p)
  (hs : TopCat.Presheaf.IsCompatible (logFormPresheaf D p) U sf)

def opens (i : ι) : Opens X.space := U i ⊓ D.openComplement

include hs in
theorem compatible : TopCat.Presheaf.IsCompatible (holomorphicFormPresheaf X p)
    (opens D U) (fun i => (sf i).val) := by
  intro i j
  apply Subtype.ext
  funext e z
  have hh := congrArg (fun a : LogarithmicForm D (U i ⊓ U j) p => a.val.val e z) (hs i j)
  change (if z ∈ chartDomain X (((U i ⊓ U j : Opens X.space) : Set X.space) ∩ D.openComplement) e
      then (sf i).val.val e z else 0) =
    (if z ∈ chartDomain X (((U i ⊓ U j : Opens X.space) : Set X.space) ∩ D.openComplement) e
      then (sf j).val.val e z else 0) at hh
  change (if z ∈ chartDomain X (opens D U i ⊓ opens D U j : Opens X.space) e
      then (sf i).val.val e z else 0) =
    (if z ∈ chartDomain X (opens D U i ⊓ opens D U j : Opens X.space) e
      then (sf j).val.val e z else 0)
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
  formRestrict X (domain_le D U) p
    (HolomorphicFormGluing.form (opens D U) (fun i => (sf i).val) (compatible D U sf hs))

theorem restriction (i : ι) :
    formRestrict X (Set.inter_subset_inter_left _ (le_iSup U i)) p (form D U sf hs) = (sf i).val := by
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e then
    (if z ∈ chartDomain X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) e then
      HolomorphicFormGluing.raw (opens D U) (fun i => (sf i).val) e z else 0) else 0) =
    (sf i).val.val e z
  by_cases hz : z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e
  · have hV : z ∈ chartDomain X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) e :=
      ⟨hz.1,interior_mono (Set.inter_subset_inter_left _ (le_iSup U i)) hz.2⟩
    rw [if_pos hz,if_pos hV]
    exact HolomorphicFormGluing.raw_eq (opens D U) (fun i => (sf i).val) (compatible D U sf hs) i e z hz
  · exact (if_neg hz).trans ((sf i).val.property.1.1 e z hz).symm

theorem pole : HasSimplePole D (iSup U : Opens X.space) p (form D U sf hs) := by
  apply SimplePoleLocality.of_local
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨U i,hi,?_⟩
  have he : (iSup U : Opens X.space) ⊓ U i = U i := inf_eq_right.mpr (le_iSup U i)
  apply (SimplePoleLocality.domain_eq D (congrArg (fun W : Opens X.space => (W : Set X.space)) he)
    Set.inter_subset_left (le_iSup U i) p (form D U sf hs)).2
  rw [restriction D U sf hs i]
  exact (sf i).property.1

theorem derivative_pole : HasSimplePole D (iSup U : Opens X.space) (p+1)
    (formDerivative X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) p (form D U sf hs)) := by
  apply SimplePoleLocality.of_local
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨U i,hi,?_⟩
  have he : (iSup U : Opens X.space) ⊓ U i = U i := inf_eq_right.mpr (le_iSup U i)
  apply (SimplePoleLocality.domain_eq D (congrArg (fun W : Opens X.space => (W : Set X.space)) he)
    Set.inter_subset_left (le_iSup U i) (p+1)
      (formDerivative X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) p
        (form D U sf hs))).2
  have hd := LinearMap.congr_fun (formDerivative_restrict X
    (Set.inter_subset_inter_left (D.openComplement : Set X.space) (le_iSup U i)) p) (form D U sf hs)
  change formDerivative X ((U i : Set X.space) ∩ D.openComplement) p
      (formRestrict X (Set.inter_subset_inter_left _ (le_iSup U i)) p (form D U sf hs)) =
    formRestrict X (Set.inter_subset_inter_left _ (le_iSup U i)) (p+1)
      (formDerivative X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) p (form D U sf hs)) at hd
  rw [← hd,restriction D U sf hs i]
  exact (sf i).property.2

def glued : LogarithmicForm D (iSup U : Opens X.space) p :=
  ⟨form D U sf hs,pole D U sf hs,derivative_pole D U sf hs⟩

theorem section_restriction (i : ι) :
    logFormRestrict D (le_iSup U i) p (glued D U sf hs) = sf i := by
  apply Subtype.ext
  exact restriction D U sf hs i

theorem unique (b : LogarithmicForm D (iSup U : Opens X.space) p)
    (hb : ∀ i, logFormRestrict D (le_iSup U i) p b = sf i) : b = glued D U sf hs := by
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (((iSup U : Opens X.space) : Set X.space) ∩ D.openComplement) e
  · have hy : e.val.symm z ∈ iSup U := (interior_subset hz.2).1
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    have hzi : z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e := by
      refine ⟨hz.1,?_⟩
      rw [interior_inter,(U i).isOpen.interior_eq,D.openComplement.isOpen.interior_eq]
      exact ⟨hi,(interior_subset hz.2).2⟩
    have hh := (hb i).trans (section_restriction D U sf hs i).symm
    have hv := congrArg (fun a : LogarithmicForm D (U i) p => a.val.val e z) hh
    change (if z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e then b.val.val e z else 0) =
      (if z ∈ chartDomain X ((U i : Set X.space) ∩ D.openComplement) e
        then (glued D U sf hs).val.val e z else 0) at hv
    simpa only [if_pos hzi] using hv
  · exact (b.val.property.1.1 e z hz).trans ((glued D U sf hs).val.property.1.1 e z hz).symm

theorem isSheaf (X : AnalyticManifold) (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.space) (logFormPresheaf D p) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hs
  exact ⟨glued D U sf hs,section_restriction D U sf hs,fun b hb => unique D U sf hs b hb⟩

end CodexAIGC.LogFormGluing
