import CodexAIGCLogarithmicTopWeightSplit
import CodexAIGCSec02OrderedResidueSlice
import CodexAIGCFiniteBranchPermutation

noncomputable section
set_option autoImplicit false

open Set

namespace CodexAIGC.Sec02ResidueCoordinateFaces

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicTopWeightSplit
open AlternatingCoordinateWedgeCoefficient Sec02OrderedResidueSlice

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

private def labelEmbedding (K : Finset (Fin X.dimension)) (hK : K ⊆ branches c) :
    ↥K ↪ Fin D.count where
  toFun i := c.label ⟨i.val.val, (Finset.mem_filter.mp (hK i.property)).2⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun k : Fin c.branches => k.val) (c.label.injective h)

/-- The divisor labels belonging to a coordinate face of this chart. -/
def labels (K : Finset (Fin X.dimension)) (hK : K ⊆ branches c) : Finset (Fin D.count) :=
  K.attach.map (labelEmbedding c K hK)

theorem card_labels (K : Finset (Fin X.dimension)) (hK : K ⊆ branches c) :
    (labels c K hK).card = K.card := by
  simp only [labels, Finset.card_map, Finset.card_attach]

theorem mem_labels_iff {K : Finset (Fin X.dimension)} (hK : K ⊆ branches c)
    (j : Fin D.count) :
    j ∈ labels c K hK ↔ ∃ i : Fin c.branches,
      Fin.castLE c.branches_le i ∈ K ∧ c.label i = j := by
  constructor
  · intro hj
    obtain ⟨i, _, hij⟩ := Finset.mem_map.mp hj
    let a : Fin c.branches := ⟨i.val.val, (Finset.mem_filter.mp (hK i.property)).2⟩
    have hi : Fin.castLE c.branches_le a = i.val := Fin.ext rfl
    exact ⟨a, hi.symm ▸ i.property, hij⟩
  · rintro ⟨i, hi, rfl⟩
    let a : ↥K := ⟨Fin.castLE c.branches_le i, hi⟩
    refine Finset.mem_map.mpr ⟨a, Finset.mem_attach _ _, ?_⟩
    apply congrArg c.label
    exact Fin.ext rfl

/-- Within the source of the adapted chart, the open coordinate face
with exactly the given zeros is the clean locus of the labeled intersection. -/
theorem zero_coordinates_iff_clean {K : Finset (Fin X.dimension)} (hK : K ⊆ branches c)
    {y : X.space} (hy : y ∈ c.chart.val.source) :
    (∀ i : Fin c.branches, c.chart.val y (Fin.castLE c.branches_le i) = 0 ↔
      Fin.castLE c.branches_le i ∈ K) ↔
    (∀ j : Fin D.count, y ∈ D.component j ↔ j ∈ labels c K hK) := by
  constructor
  · intro h j
    rw [c.component_equation j y hy, mem_labels_iff c hK j]
    constructor
    · rintro ⟨i, hij, hi⟩
      exact ⟨i, (h i).mp hi, hij⟩
    · rintro ⟨i, hi, hij⟩
      exact ⟨i, hij, (h i).mpr hi⟩
  · intro h i
    specialize h (c.label i)
    rw [c.component_equation (c.label i) y hy, mem_labels_iff c hK (c.label i)] at h
    constructor
    · intro hi
      obtain ⟨k, hk, he⟩ := h.mp ⟨i, rfl, hi⟩
      exact c.label.injective he ▸ hk
    · intro hi
      obtain ⟨k, he, hk⟩ := h.mpr ⟨i, hi, rfl⟩
      exact c.label.injective he ▸ hk

/-- Reorder the coordinates of the given chart so that the branches of
the indicated intersection occur first, in the original label order. -/
theorem exists_ordered_permutation (I : Finset (Fin D.count)) (y : intersectionSpace D I)
    (hy : y.val ∈ c.chart.val.source) :
    ∃ (h : I.card ≤ c.branches) (s : Equiv.Perm (Fin c.branches)),
      ∀ j : Fin I.card, c.label (s (Fin.castLE h j)) = orderedLabel I j := by
  have he (j : Fin I.card) : ∃ a : Fin c.branches, c.label a = orderedLabel I j := by
    obtain ⟨a, ha, _⟩ := (c.component_equation (orderedLabel I j) y.val hy).mp
      (y.property (orderedLabel I j) (orderedLabel_mem I j))
    exact ⟨a, ha⟩
  choose a ha using he
  have hi : Function.Injective a := by
    intro j k hjk
    apply (orderedLabel_strictMono I).injective
    exact (ha j).symm.trans ((congrArg c.label hjk).trans (ha k))
  have h : I.card ≤ c.branches := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a hi
  obtain ⟨s, hs⟩ := FiniteBranchPermutation.exists_ordered h (⟨a, hi⟩ : Fin I.card ↪ Fin c.branches)
  exact ⟨h, s, fun j => (congrArg c.label (hs j)).trans (ha j)⟩

/-- The ordered normals of the labeled intersection have exactly the
support of the original coordinate face. -/
theorem ordered_support {K : Finset (Fin X.dimension)} (hK : K ⊆ branches c)
    (h : (labels c K hK).card ≤ c.branches) (s : Equiv.Perm (Fin c.branches))
    (hs : ∀ j : Fin (labels c K hK).card,
      c.label (s (Fin.castLE h j)) = orderedLabel (labels c K hK) j) :
    coordinateSet (fun j : Fin (labels c K hK).card =>
      Fin.castLE c.branches_le (s (Fin.castLE h j))) = K := by
  let I := labels c K hK
  ext i
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    have hj : c.label (s (Fin.castLE h j)) ∈ I := by
      rw [hs j]
      exact orderedLabel_mem I j
    obtain ⟨u, hu, he⟩ := (mem_labels_iff c hK _).mp hj
    exact (c.label.injective he) ▸ hu
  · intro hi
    let u : Fin c.branches := ⟨i.val, (Finset.mem_filter.mp (hK hi)).2⟩
    have hu : Fin.castLE c.branches_le u = i := Fin.ext rfl
    have hj : c.label u ∈ I := (mem_labels_iff c hK _).mpr ⟨u, hu.symm ▸ hi, rfl⟩
    obtain ⟨j, he⟩ := exists_orderedLabel_eq (D := D) (I := I) _ hj
    have hEq : s (Fin.castLE h j) = u := c.label.injective ((hs j).trans he)
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, (congrArg (Fin.castLE c.branches_le) hEq).trans hu⟩

/-- A chart point with exactly the zero coordinates of one face is
represented by a clean point of the original labeled intersection. -/
theorem exists_clean_stratum_point {K : Finset (Fin X.dimension)} (hK : K ⊆ branches c)
    {y : X.space} (hy : y ∈ c.chart.val.source)
    (hz : ∀ i : Fin c.branches, c.chart.val y (Fin.castLE c.branches_le i) = 0 ↔
      Fin.castLE c.branches_le i ∈ K) :
    let I := labels c K hK
    ∃ t : (intersectionModel D I).analytic.space,
      (intersectionModel D I).map t = y ∧ t ∈ (intersectionBoundary D I).divisor.openComplement := by
  let I := labels c K hK
  let M := intersectionModel D I
  let E := intersectionBoundary D I
  have h := (zero_coordinates_iff_clean c hK hy).mp hz
  let y' : intersectionSpace D I := ⟨y, fun j hj => (h j).mpr hj⟩
  let t := M.underlying.symm y'
  have ht : M.underlying t = y' := M.underlying.apply_symm_apply y'
  refine ⟨t, congrArg Subtype.val ht, ?_⟩
  intro hbad
  change t ∈ ⋃ k, E.divisor.component k at hbad
  obtain ⟨k, hk⟩ := mem_iUnion.mp hbad
  have hj : (M.underlying t).val ∈ D.component (E.labels k).val := (E.component_eq k t).mp hk
  rw [ht] at hj
  exact (E.labels k).property ((h _).mp hj)

#print axioms card_labels
#print axioms zero_coordinates_iff_clean
#print axioms exists_ordered_permutation
#print axioms ordered_support
#print axioms exists_clean_stratum_point

end CodexAIGC.Sec02ResidueCoordinateFaces
