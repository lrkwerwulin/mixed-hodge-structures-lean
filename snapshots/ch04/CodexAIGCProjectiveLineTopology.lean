import CodexAIGCProjectiveLineCoordinates
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Constructions

noncomputable section
set_option autoImplicit false

open Topology

namespace CodexAIGC.ProjectiveLineCoordinates

variable {K : Type*} [NormedField K] {n : ℕ}

abbrev NonzeroVector (K : Type*) [Zero K] (n : ℕ) := {v : Fin (n+1) → K // v ≠ 0}

def spanLine (v : NonzeroVector K n) : Line K n :=
  ⟨Submodule.span K {v.val}, finrank_span_singleton v.property⟩

theorem spanLine_surjective : Function.Surjective (spanLine (K := K) (n := n)) := by
  intro L
  have hn : L.val ≠ ⊥ := by
    intro h
    have hd := congrArg (fun S : Submodule K (Fin (n+1) → K) => Module.finrank K S) h
    exact Nat.one_ne_zero (L.property.symm.trans (hd.trans (finrank_bot K (Fin (n+1) → K))))
  obtain ⟨v, hv, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨⟨v, hnz⟩, Subtype.ext (span_eq_of_mem hv hnz)⟩

/-- The Euclidean quotient topology from the nonzero homogeneous vectors. -/
scoped instance : TopologicalSpace (Line K n) :=
  .coinduced (spanLine (K := K) (n := n)) inferInstance

theorem isQuotientMap_spanLine : IsQuotientMap (spanLine (K := K) (n := n)) :=
  ⟨⟨rfl⟩, spanLine_surjective⟩

def chartSource (i : Fin (n+1)) : Set (Line K n) := {L | ∃ v ∈ L.val, v i ≠ 0}

theorem spanLine_mem_source (i : Fin (n+1)) (v : NonzeroVector K n) :
    spanLine v ∈ chartSource i ↔ v.val i ≠ 0 := by
  constructor
  · rintro ⟨w, hw, hw'⟩ h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    apply hw'
    rw [← hc]
    change c * v.val i = 0
    rw [h, mul_zero]
  · intro h
    exact ⟨v.val, Submodule.subset_span (Set.mem_singleton _), h⟩

theorem isOpen_chartSource (i : Fin (n+1)) : IsOpen (chartSource (K := K) i) := by
  rw [← isQuotientMap_spanLine.isOpen_preimage]
  have h : (spanLine (K := K)) ⁻¹' chartSource i = {v | v.val i ≠ 0} := by
    ext v
    exact spanLine_mem_source i v
  rw [h]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem chartSource_covers (L : Line K n) : ∃ i, L ∈ chartSource i := by
  obtain ⟨v, rfl⟩ := spanLine_surjective L
  classical
  by_contra! h
  apply v.property
  funext i
  by_contra hi
  exact h i ((spanLine_mem_source i v).2 hi)

theorem continuous_coordinates (i : Fin (n+1)) : Continuous (coordinates (K := K) i) := by
  let S := chartSource (K := K) i
  have q : IsQuotientMap (S.restrictPreimage spanLine) :=
    isQuotientMap_spanLine.restrictPreimage_isOpen (isOpen_chartSource i)
  apply q.continuous_iff.2
  apply continuous_pi
  intro j
  let V := (spanLine (K := K)) ⁻¹' S
  have hcoord (k : Fin (n+1)) : Continuous (fun v : V => v.val.val k) :=
    ((continuous_apply k).comp continuous_subtype_val).comp continuous_subtype_val
  have hn (v : V) : v.val.val i ≠ 0 := (spanLine_mem_source i v.val).1 v.property
  have ratio : (fun v : V => (coordinates i (S.restrictPreimage spanLine v)) j) =
      (fun v : V => v.val.val (i.succAbove j) / v.val.val i) := by
    funext v
    exact coordinates_ratio i (S.restrictPreimage spanLine v)
      (Submodule.subset_span (Set.mem_singleton _)) (hn v) j
  change Continuous (fun v : V => (coordinates i (S.restrictPreimage spanLine v)) j)
  rw [ratio]
  exact (hcoord (i.succAbove j)).div (hcoord i) hn

theorem continuous_representative (i : Fin (n+1)) : Continuous (representative (K := K) i) := by
  apply continuous_pi
  intro j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simpa using (continuous_const : Continuous (fun _ : Fin n → K => (1 : K)))
  · simpa using (continuous_apply k : Continuous (fun z : Fin n → K => z k))

theorem continuous_line (i : Fin (n+1)) : Continuous (line (K := K) i) := by
  have hn (z : Fin n → K) : representative i z ≠ 0 := by
    intro h
    have hi : representative i z i = 0 := congrFun h i
    simp at hi
  have hc := isQuotientMap_spanLine.continuous.comp ((continuous_representative i).subtype_mk hn)
  exact hc.subtype_mk fun z => (spanLine_mem_source i ⟨representative i z, hn z⟩).2 (by simp)

/-- The nonvanishing chart is an actual homeomorphism to affine coordinates. -/
def homeomorph (i : Fin (n+1)) : Domain (K := K) i ≃ₜ (Fin n → K) where
  toEquiv := chart i
  continuous_toFun := continuous_coordinates i
  continuous_invFun := continuous_line i

end CodexAIGC.ProjectiveLineCoordinates
