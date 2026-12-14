import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.NormNum

/-! The two open arcs of a period-one circle and the two connected
components of their actual overlap. -/
noncomputable section
set_option autoImplicit false

open TopologicalSpace Set

namespace CodexAIGC.AddCircleTwoArcCover

abbrev Circle := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def arc (a : ℝ) : Opens Circle :=
  ⟨{(a : Circle)}ᶜ, isOpen_compl_singleton⟩

/-- The quotient coordinate on the arc missing the image of its left endpoint. -/
def arcChart (a : ℝ) : ↥(Ioo a (a + 1)) ≃ₜ arc a :=
  (AddCircle.openPartialHomeomorphCoe (p := (1 : ℝ)) (a := a)).toHomeomorphSourceTarget

private theorem coe_eq_iff (x y : ℝ) (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) :
    (x : Circle) = y ↔ x = y := by
  apply AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
  · simpa only [zero_add] using hx
  · simpa only [zero_add] using hy

private theorem half_mem : (1 / 2 : ℝ) ∈ Ico 0 1 := by
  norm_num [mem_Ico]

theorem cover : arc 0 ⊔ arc (1 / 2) = ⊤ := by
  have h0 : (0 : ℝ) ∈ Ico 0 1 := by norm_num [mem_Ico]
  have h : ((0 : ℝ) : Circle) ≠ ((1 / 2 : ℝ) : Circle) := by
    intro he
    have hz := (coe_eq_iff 0 (1 / 2) h0 half_mem).mp he
    norm_num at hz
  ext z
  change (z ≠ ((0 : ℝ) : Circle) ∨ z ≠ ((1 / 2 : ℝ) : Circle)) ↔ True
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  by_cases hz : z = ((0 : ℝ) : Circle)
  · exact Or.inr (fun hz' => h (hz.symm.trans hz'))
  · exact Or.inl hz

private abbrev PuncturedInterval := Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)}

private def overlapInterval :
    ↥PuncturedInterval ≃ₜ (arc 0 ⊓ arc (1 / 2) : Opens Circle) := by
  let e := AddCircle.openPartialHomeomorphCoe (p := (1 : ℝ)) (a := 0)
  have hs : PuncturedInterval ⊆ e.source := by
    intro x hx
    change x ∈ Ioo (0 : ℝ) (0 + 1)
    simpa only [zero_add] using hx.1
  apply e.homeomorphOfImageSubsetSource hs
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (x : Circle) ≠ ((0 : ℝ) : Circle) ∧
      (x : Circle) ≠ ((1 / 2 : ℝ) : Circle)
    refine ⟨e.map_source (hs hx), ?_⟩
    intro he
    have hx' : x ∈ Ico 0 1 := ⟨hx.1.1.le, hx.1.2⟩
    exact hx.2 (mem_singleton_iff.mpr ((coe_eq_iff x (1 / 2) hx' half_mem).mp he))
  · intro hz
    have hz0 : z ∈ e.target := hz.1
    refine ⟨e.symm z, ⟨?_, ?_⟩, e.right_inv hz0⟩
    · have hz' := e.map_target hz0
      change e.symm z ∈ Ioo (0 : ℝ) (0 + 1) at hz'
      simpa only [zero_add] using hz'
    · intro hbad
      have he : e.symm z = (1 / 2 : ℝ) := mem_singleton_iff.mp hbad
      have hz' := e.right_inv hz0
      rw [he] at hz'
      exact hz.2 hz'.symm

private theorem interval_split :
    PuncturedInterval = Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 := by
  ext x
  simp only [PuncturedInterval, mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨hx0, h⟩
    · exact Or.inr ⟨h, hx1⟩
  · rintro (⟨hx0, h⟩ | ⟨h, hx1⟩)
    · exact ⟨⟨hx0, h.trans (by norm_num)⟩, ne_of_lt h⟩
    · exact ⟨⟨(by norm_num : (0 : ℝ) < 1 / 2).trans h, hx1⟩, ne_of_gt h⟩

private def disjointOpenUnion {s t : Set ℝ} (hs : IsOpen s) (ht : IsOpen t)
    (hd : Disjoint s t) : ↥(s ∪ t) ≃ₜ (s ⊕ t) := by
  classical
  let e := (Equiv.Set.union hd).symm
  have ec : Continuous e :=
    continuous_sum_dom.2 ⟨continuous_inclusion subset_union_left,
      continuous_inclusion subset_union_right⟩
  have eo : IsOpenMap e :=
    isOpenMap_sum.2 ⟨hs.isOpenMap_inclusion subset_union_left,
      ht.isOpenMap_inclusion subset_union_right⟩
  exact (e.toHomeomorphOfContinuousOpen ec eo).symm

/-- The actual intersection consists of the two complementary interval parts. -/
def overlap : (arc 0 ⊓ arc (1 / 2) : Opens Circle) ≃ₜ
    (↥(Ioo (0 : ℝ) (1 / 2)) ⊕ ↥(Ioo (1 / 2 : ℝ) 1)) :=
  overlapInterval.symm.trans ((Homeomorph.setCongr interval_split).trans
    (disjointOpenUnion isOpen_Ioo isOpen_Ioo (Set.disjoint_left.mpr (by
      intro _ hx hy
      exact (not_lt_of_ge hx.2.le) hy.1))))

end CodexAIGC.AddCircleTwoArcCover

#print axioms CodexAIGC.AddCircleTwoArcCover.arcChart
#print axioms CodexAIGC.AddCircleTwoArcCover.cover
#print axioms CodexAIGC.AddCircleTwoArcCover.overlap
