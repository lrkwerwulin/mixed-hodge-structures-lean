import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The usual projective coordinate chart, expressed on the actual
one-dimensional submodules used for projective points. -/

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.ProjectiveLineCoordinates

variable {K : Type*} [Field K] {n : ℕ}

abbrev Line (K : Type*) [Field K] (n : ℕ) :=
  {L : Submodule K (Fin (n+1) → K) // Module.finrank K L = 1}

/-- Lines on which the `i`-th homogeneous coordinate is nonzero. -/
abbrev Domain (i : Fin (n+1)) := {L : Line K n // ∃ v ∈ L.val, v i ≠ 0}

theorem span_eq_of_mem {L : Line K n} {v : Fin (n+1) → K}
    (hv : v ∈ L.val) (hnz : v ≠ 0) : Submodule.span K {v} = L.val := by
  apply le_antisymm
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hv)
  · intro w hw
    have hx : (⟨v, hv⟩ : L.val) ≠ 0 := by
      intro h
      exact hnz (congrArg Subtype.val h)
    obtain ⟨c, h⟩ := exists_smul_eq_of_finrank_eq_one L.property hx ⟨w, hw⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val h⟩

private theorem exists_normalized (i : Fin (n+1)) (L : Domain (K := K) i) :
    ∃ v ∈ L.val.val, v i = 1 := by
  obtain ⟨v, hv, hi⟩ := L.property
  refine ⟨(v i)⁻¹ • v, L.val.val.smul_mem _ hv, ?_⟩
  exact inv_mul_cancel₀ hi

def normalized (i : Fin (n+1)) (L : Domain (K := K) i) : Fin (n+1) → K :=
  Classical.choose (exists_normalized i L)

theorem normalized_mem (i : Fin (n+1)) (L : Domain (K := K) i) :
    normalized i L ∈ L.val.val := (Classical.choose_spec (exists_normalized i L)).1

@[simp] theorem normalized_at (i : Fin (n+1)) (L : Domain (K := K) i) :
    normalized i L i = 1 := (Classical.choose_spec (exists_normalized i L)).2

theorem normalized_unique (i : Fin (n+1)) (L : Domain (K := K) i)
    {v : Fin (n+1) → K} (hv : v ∈ L.val.val) (hi : v i = 1) :
    normalized i L = v := by
  let x : L.val.val := ⟨normalized i L, normalized_mem i L⟩
  let y : L.val.val := ⟨v, hv⟩
  have hx : x ≠ 0 := by
    intro h
    have hzero : normalized i L i = 0 := congrArg (fun w : L.val.val => w.val i) h
    simp at hzero
  obtain ⟨c, h⟩ := exists_smul_eq_of_finrank_eq_one L.val.property hx y
  have hc : c = 1 := by
    have hi' : c * normalized i L i = v i := congrArg (fun w : L.val.val => w.val i) h
    simpa [hi] using hi'
  subst c
  simpa [x, y] using congrArg Subtype.val h

def coordinates (i : Fin (n+1)) (L : Domain (K := K) i) : Fin n → K :=
  fun j => normalized i L (i.succAbove j)

theorem coordinates_ratio (i : Fin (n+1)) (L : Domain (K := K) i)
    {v : Fin (n+1) → K} (hv : v ∈ L.val.val) (hi : v i ≠ 0) (j : Fin n) :
    coordinates i L j = v (i.succAbove j) / v i := by
  have h := normalized_unique i L (L.val.val.smul_mem (v i)⁻¹ hv) (inv_mul_cancel₀ hi)
  rw [coordinates, h]
  change (v i)⁻¹ * v (i.succAbove j) = v (i.succAbove j) / v i
  rw [div_eq_mul_inv, mul_comm]

def representative (i : Fin (n+1)) (z : Fin n → K) : Fin (n+1) → K :=
  Fin.insertNth (α := fun _ => K) i 1 z

@[simp] theorem representative_at (i : Fin (n+1)) (z : Fin n → K) :
    representative i z i = 1 := by simp [representative]

@[simp] theorem representative_succAbove (i : Fin (n+1)) (z : Fin n → K) (j : Fin n) :
    representative i z (i.succAbove j) = z j := by simp [representative]

private theorem representative_ne_zero (i : Fin (n+1)) (z : Fin n → K) :
    representative i z ≠ 0 := by
  intro h
  have hi : representative i z i = 0 := congrFun h i
  simp at hi

def line (i : Fin (n+1)) (z : Fin n → K) : Domain (K := K) i :=
  ⟨⟨Submodule.span K {representative i z}, finrank_span_singleton (representative_ne_zero i z)⟩,
    representative i z, Submodule.subset_span (Set.mem_singleton _), by simp⟩

theorem coordinates_line (i : Fin (n+1)) (z : Fin n → K) : coordinates i (line i z) = z := by
  funext j
  exact (coordinates_ratio i (line i z) (Submodule.subset_span (Set.mem_singleton _))
    (by simp) j).trans (by simp)

theorem representative_coordinates (i : Fin (n+1)) (L : Domain (K := K) i) :
    representative i (coordinates i L) = normalized i L := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp
  · simp [coordinates]

theorem line_coordinates (i : Fin (n+1)) (L : Domain (K := K) i) : line i (coordinates i L) = L := by
  apply Subtype.ext
  apply Subtype.ext
  change Submodule.span K {representative i (coordinates i L)} = L.val.val
  rw [representative_coordinates]
  refine span_eq_of_mem (normalized_mem i L) ?_
  intro h
  have hi : normalized i L i = 0 := congrFun h i
  simp at hi

/-- The affine coordinate parametrization, with the standard inverse
obtained by inserting 1 into the homogeneous coordinates. -/
def chart (i : Fin (n+1)) : Domain (K := K) i ≃ (Fin n → K) where
  toFun := coordinates i
  invFun := line i
  left_inv := line_coordinates i
  right_inv := coordinates_line i

end CodexAIGC.ProjectiveLineCoordinates
